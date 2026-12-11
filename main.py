# -*- coding: utf-8 -*-
"""
Boom Trade - Bot de trading SPOT Binance
Strategie : "cassure de calme" sur bougies 1h
  1) detecter une phase de calme (amplitude faible pendant N heures)
  2) entrer des qu'une bougie verte depasse le volume moyen du calme de +X %
  3) suivre la tendance, fermer quand le prix recule de -Y % depuis le plus haut atteint
AVERTISSEMENT : code educatif, sans garantie. Le trading comporte un risque de perte totale.
"""
import os
import json
import time
import hmac
import hashlib
import threading
import traceback
from decimal import Decimal, ROUND_DOWN
from urllib.parse import urlencode

import requests

# --------------------------------------------------------------------------
# Stablecoins / monnaies fiat exclus (actifs de base)
# --------------------------------------------------------------------------
STABLECOINS = {
    "USDT", "USDC", "BUSD", "TUSD", "FDUSD", "DAI", "USDP", "PAX", "USDD", "USDE",
    "USD1", "PYUSD", "RLUSD", "BFUSD", "XUSD", "USDS", "GUSD", "FRAX", "LUSD", "SUSD",
    "UST", "EUR", "EURI", "EURC", "AEUR", "GBP", "AUD", "BRL", "TRY", "TRYB", "BIDR",
    "IDRT", "BKRW", "BVND", "UAH", "RUB", "NGN", "ZAR", "PLN", "RON", "ARS", "JPY",
    "MXN", "COP", "CZK", "PAXG", "XAUT",
}

DEFAULTS = {
    "api_key": "",
    "api_secret": "",
    "paper": True,            # mode simulation (aucun ordre reel)
    "testnet": False,         # utiliser https://testnet.binance.vision
    "quote": "USDT",          # monnaie de cotation
    "trade_amount": 15.0,     # montant par trade (en quote)
    "max_positions": 3,
    "price_min": 0.0,         # filtre prix (0 = pas de limite)
    "price_max": 0.0,
    "min_vol_24h": 300000.0,  # volume 24h minimum en quote (liquidite)
    "calm_range": 4.0,        # amplitude max (%) de la zone de calme
    "calm_min_h": 24,         # duree de calme minimum (heures)
    "calm_max_h": 0,          # duree de calme maximum (0 = illimite)
    "vol_spike": 300.0,       # volume de la bougie >= moyenne du calme +X %
    "need_break": True,       # cloture/prix au-dessus du plus haut du calme
    "max_jump": 15.0,         # ne pas acheter si deja +X % au-dessus du calme (0 = off)
    "use_live": True,         # analyser la bougie 1h en cours (entree plus rapide)
    "trail_pct": 5.0,         # fermeture si recul de -X % depuis le sommet
    "stop_loss": 0.0,         # stop-loss fixe depuis l'entree (0 = off)
    "scan_interval": 60,      # secondes entre deux scans
    "monitor_interval": 3,    # secondes entre deux verifications des positions
    "cooldown_h": 6,          # pause (h) sur un jeton apres fermeture
    "exclude": "",            # jetons/paires exclus en plus : "PEPE,SHIBUSDT"
}

FIELDS = [
    ("api_key", "Cle API", "str"),
    ("api_secret", "Secret API", "secret"),
    ("paper", "Mode simulation", "bool"),
    ("testnet", "Testnet Binance", "bool"),
    ("quote", "Monnaie de cotation", "str"),
    ("trade_amount", "Montant / trade", "float"),
    ("max_positions", "Positions max", "int"),
    ("price_min", "Prix min (0=off)", "float"),
    ("price_max", "Prix max (0=off)", "float"),
    ("min_vol_24h", "Volume 24h min", "float"),
    ("calm_range", "Amplitude calme max %", "float"),
    ("calm_min_h", "Duree calme min (h)", "int"),
    ("calm_max_h", "Duree calme max (h, 0=off)", "int"),
    ("vol_spike", "Volume +X % (signal)", "float"),
    ("need_break", "Exiger cassure du haut", "bool"),
    ("max_jump", "Hausse max deja faite %", "float"),
    ("use_live", "Bougie en cours", "bool"),
    ("trail_pct", "Recul depuis sommet -X %", "float"),
    ("stop_loss", "Stop-loss % (0=off)", "float"),
    ("scan_interval", "Intervalle scan (s)", "int"),
    ("monitor_interval", "Suivi positions (s)", "int"),
    ("cooldown_h", "Pause apres vente (h)", "int"),
    ("exclude", "Exclure (A,B,...)", "str"),
]


# --------------------------------------------------------------------------
# Outils
# --------------------------------------------------------------------------
def floor_step(qty, step):
    s = Decimal(str(step))
    if s <= 0:
        return Decimal(str(qty))
    return (Decimal(str(qty)) / s).to_integral_value(rounding=ROUND_DOWN) * s


def fmt_dec(d):
    txt = format(Decimal(d).normalize(), "f")
    return txt


def calm_length(candles, max_range_pct):
    """Nombre de bougies consecutives (en partant de la plus recente) dont
    l'amplitude globale (plus haut - plus bas) reste <= max_range_pct."""
    hi, lo, n = None, None, 0
    for k in reversed(candles):
        h, l = float(k[2]), float(k[3])
        nh = h if hi is None else max(hi, h)
        nl = l if lo is None else min(lo, l)
        if nl <= 0 or (nh - nl) / nl * 100.0 > max_range_pct:
            break
        hi, lo, n = nh, nl, n + 1
    return n, hi, lo


def analyse(klines, cfg, now_ms=None):
    """Retourne un dict signal ou None.
    kline = [openTime, open, high, low, close, volume, closeTime, quoteVolume, ...]"""
    now_ms = now_ms if now_ms is not None else time.time() * 1000
    if len(klines) < 3:
        return None
    live = int(klines[-1][6]) >= now_ms
    if live and cfg["use_live"]:
        signal, history = klines[-1], klines[:-1]
    else:
        if live:
            klines = klines[:-1]
        signal, history = klines[-1], klines[:-1]
        # bougie cloturee : on n'accepte que si elle vient de se fermer (< 20 min)
        if now_ms - int(signal[6]) > 20 * 60 * 1000:
            return None

    n, hi, lo = calm_length(history, cfg["calm_range"])
    if n < max(1, int(cfg["calm_min_h"])):
        return None
    if int(cfg["calm_max_h"]) > 0 and n > int(cfg["calm_max_h"]):
        return None

    calm = history[-n:]
    avg_qv = sum(float(k[7]) for k in calm) / n
    if avg_qv <= 0:
        return None

    o, c, qv = float(signal[1]), float(signal[4]), float(signal[7])
    vol_pct = (qv / avg_qv - 1.0) * 100.0
    if vol_pct < cfg["vol_spike"]:
        return None
    if c <= o:                       # bougie verte uniquement
        return None
    if cfg["need_break"] and c <= hi:
        return None
    jump = (c / hi - 1.0) * 100.0
    if cfg["max_jump"] > 0 and jump > cfg["max_jump"]:
        return None
    return {
        "price": c, "calm_hours": n, "calm_high": hi, "calm_low": lo,
        "calm_range": (hi - lo) / lo * 100.0, "vol_pct": vol_pct,
        "jump": jump, "candle_time": int(signal[0]), "live": bool(live and cfg["use_live"]),
    }


# --------------------------------------------------------------------------
# Client Binance REST minimal
# --------------------------------------------------------------------------
class Binance:
    def __init__(self, key, secret, testnet=False):
        self.base = "https://testnet.binance.vision" if testnet else "https://api.binance.com"
        self.s = requests.Session()
        if key:
            self.s.headers["X-MBX-APIKEY"] = key
        self.secret = (secret or "").encode()
        self.offset = 0

    def sync_time(self):
        st = self.request("GET", "/api/v3/time")["serverTime"]
        self.offset = int(st) - int(time.time() * 1000)

    def request(self, method, path, params=None, signed=False):
        params = dict(params or {})
        if signed:
            params["timestamp"] = int(time.time() * 1000) + self.offset
            params["recvWindow"] = 10000
            q = urlencode(params)
            q += "&signature=" + hmac.new(self.secret, q.encode(), hashlib.sha256).hexdigest()
        else:
            q = urlencode(params)
        url = self.base + path + ("?" + q if q else "")
        r = self.s.request(method, url, timeout=20)
        if r.status_code in (418, 429):
            time.sleep(int(r.headers.get("Retry-After", "60")))
            raise Exception("Limite de requetes Binance atteinte (%s)" % r.status_code)
        if r.status_code >= 400:
            raise Exception("HTTP %s : %s" % (r.status_code, r.text[:300]))
        return r.json()

    def get(self, path, params=None, signed=False):
        return self.request("GET", path, params, signed)

    def post(self, path, params=None, signed=True):
        return self.request("POST", path, params, signed)


# --------------------------------------------------------------------------
# Moteur de trading
# --------------------------------------------------------------------------
class Engine:
    def __init__(self, cfg, data_dir, log, on_positions):
        self.cfg = cfg
        self.log = log
        self.on_positions = on_positions
        self.paper = cfg["paper"]
        self.client = Binance(cfg["api_key"], cfg["api_secret"], cfg["testnet"])
        self.pos_file = os.path.join(data_dir, "positions.json")
        self.lock = threading.RLock()
        self.stop_evt = threading.Event()
        self.symbols = {}
        self.symbols_ts = 0
        self.cooldown = {}
        self.last_signal = {}
        self.positions = self._load()

    # ---- persistance
    def _load(self):
        try:
            with open(self.pos_file) as f:
                return json.load(f)
        except Exception:
            return {}

    def _save(self):
        with self.lock:
            tmp = self.pos_file + ".tmp"
            with open(tmp, "w") as f:
                json.dump(self.positions, f)
            os.replace(tmp, self.pos_file)

    # ---- cycle de vie
    def start(self):
        self.stop_evt.clear()
        threading.Thread(target=self._boot, daemon=True).start()

    def stop(self):
        self.stop_evt.set()
        self.log("Arret demande.")

    def _boot(self):
        try:
            self.client.sync_time()
            self.load_symbols()
        except Exception as e:
            self.log("Erreur demarrage : %s" % e)
            return
        mode = "SIMULATION" if self.paper else ("TESTNET" if self.cfg["testnet"] else "REEL")
        self.log("Demarre en mode %s - %d paires surveillees" % (mode, len(self.symbols)))
        threading.Thread(target=self._scan_loop, daemon=True).start()
        threading.Thread(target=self._monitor_loop, daemon=True).start()

    # ---- liste des jetons
    def load_symbols(self):
        info = self.client.get("/api/v3/exchangeInfo")
        quote = self.cfg["quote"].strip().upper()
        extra = {x.strip().upper() for x in self.cfg["exclude"].replace(";", ",").split(",") if x.strip()}
        syms = {}
        for s in info.get("symbols", []):
            if s.get("status") != "TRADING" or s.get("quoteAsset") != quote:
                continue
            if not s.get("isSpotTradingAllowed", True):
                continue
            base = s["baseAsset"]
            if base in STABLECOINS or base in extra or s["symbol"] in extra:
                continue
            f = {x["filterType"]: x for x in s.get("filters", [])}
            lot = f.get("LOT_SIZE", {})
            notional = f.get("NOTIONAL") or f.get("MIN_NOTIONAL") or {}
            syms[s["symbol"]] = {
                "base": base,
                "step": lot.get("stepSize", "0.00000001"),
                "min_qty": float(lot.get("minQty", 0)),
                "min_notional": float(notional.get("minNotional", 5)),
            }
        self.symbols = syms
        self.symbols_ts = time.time()

    # ---- scan
    def _scan_loop(self):
        while not self.stop_evt.is_set():
            t0 = time.time()
            try:
                self.scan_once()
            except Exception as e:
                self.log("Erreur scan : %s" % e)
            self.stop_evt.wait(max(5, self.cfg["scan_interval"] - (time.time() - t0)))

    def scan_once(self):
        if time.time() - self.symbols_ts > 6 * 3600:
            self.client.sync_time()
            self.load_symbols()
        if len(self.positions) >= self.cfg["max_positions"]:
            return
        c = self.cfg
        now = time.time()
        cands = []
        for t in self.client.get("/api/v3/ticker/24hr"):
            sym = t["symbol"]
            if sym not in self.symbols or sym in self.positions:
                continue
            price, qv = float(t["lastPrice"]), float(t["quoteVolume"])
            if c["price_min"] > 0 and price < c["price_min"]:
                continue
            if c["price_max"] > 0 and price > c["price_max"]:
                continue
            if qv < c["min_vol_24h"]:
                continue
            if self.cooldown.get(sym, 0) > now:
                continue
            cands.append(sym)

        lookback = max(int(c["calm_min_h"]), int(c["calm_max_h"]), 100) + 3
        limit = min(1000, lookback)
        found = 0
        for sym in cands:
            if self.stop_evt.is_set() or len(self.positions) >= c["max_positions"]:
                break
            try:
                kl = self.client.get("/api/v3/klines", {"symbol": sym, "interval": "1h", "limit": limit})
            except Exception as e:
                self.log("%s klines : %s" % (sym, e))
                continue
            sig = analyse(kl, c)
            if sig and self.last_signal.get(sym) != sig["candle_time"]:
                self.last_signal[sym] = sig["candle_time"]
                found += 1
                self.log("SIGNAL %s : calme %dh (amp %.1f%%), volume +%.0f%%, prix %.8g"
                         % (sym, sig["calm_hours"], sig["calm_range"], sig["vol_pct"], sig["price"]))
                self.open_position(sym, sig)
            time.sleep(0.06)
        self.log("Scan termine : %d jetons filtres, %d signal(s)" % (len(cands), found))

    # ---- ordres
    def open_position(self, sym, sig):
        info = self.symbols[sym]
        amt = float(self.cfg["trade_amount"])
        if amt < info["min_notional"]:
            self.log("%s : montant < minimum Binance (%.2f)" % (sym, info["min_notional"]))
            return
        try:
            if self.paper:
                entry = sig["price"]
                qty = amt / entry
            else:
                r = self.client.post("/api/v3/order", {
                    "symbol": sym, "side": "BUY", "type": "MARKET",
                    "quoteOrderQty": "%.2f" % amt, "newOrderRespType": "FULL"})
                qty = float(r["executedQty"])
                if qty <= 0:
                    self.log("%s : achat non execute" % sym)
                    return
                entry = float(r["cummulativeQuoteQty"]) / qty
                fee = sum(float(x["commission"]) for x in r.get("fills", [])
                          if x.get("commissionAsset") == info["base"])
                qty -= fee
        except Exception as e:
            self.log("ACHAT %s echoue : %s" % (sym, e))
            return
        with self.lock:
            self.positions[sym] = {"base": info["base"], "qty": qty, "entry": entry,
                                   "peak": entry, "opened": time.time(), "paper": self.paper}
            self._save()
        self.log("ACHAT %s qty %.8g @ %.8g%s" % (sym, qty, entry, " (SIM)" if self.paper else ""))

    def close_position(self, sym, px, reason):
        with self.lock:
            pos = self.positions.get(sym)
            if not pos:
                return
            try:
                if pos["paper"]:
                    exit_px = px
                else:
                    info = self.symbols.get(sym)
                    if not info:
                        self.load_symbols()
                        info = self.symbols[sym]
                    acct = self.client.get("/api/v3/account", {"omitZeroBalances": "true"}, signed=True)
                    free = next((float(b["free"]) for b in acct["balances"] if b["asset"] == pos["base"]), 0.0)
                    qty = floor_step(min(pos["qty"], free), info["step"])
                    if qty <= 0 or float(qty) < info["min_qty"] or float(qty) * px < info["min_notional"]:
                        self.log("%s : quantite trop faible pour vendre, position retiree" % sym)
                        del self.positions[sym]
                        self._save()
                        return
                    r = self.client.post("/api/v3/order", {
                        "symbol": sym, "side": "SELL", "type": "MARKET",
                        "quantity": fmt_dec(qty), "newOrderRespType": "FULL"})
                    eq = float(r["executedQty"])
                    exit_px = float(r["cummulativeQuoteQty"]) / eq if eq else px
            except Exception as e:
                self.log("VENTE %s echouee : %s" % (sym, e))
                return
            pnl = (exit_px / pos["entry"] - 1.0) * 100.0
            del self.positions[sym]
            self._save()
            self.cooldown[sym] = time.time() + self.cfg["cooldown_h"] * 3600
        self.log("VENTE %s @ %.8g  P/L %+.2f%%  (%s)%s"
                 % (sym, exit_px, pnl, reason, " (SIM)" if pos["paper"] else ""))

    def close_all(self):
        def run():
            try:
                prices = {p["symbol"]: float(p["price"]) for p in self.client.get("/api/v3/ticker/price")}
                for sym in list(self.positions):
                    self.close_position(sym, prices.get(sym, self.positions[sym]["entry"]), "manuel")
            except Exception as e:
                self.log("Erreur vente globale : %s" % e)
        threading.Thread(target=run, daemon=True).start()

    # ---- suivi des positions (trailing stop)
    def _monitor_loop(self):
        last_save = 0
        while not self.stop_evt.is_set():
            try:
                if self.positions:
                    prices = {p["symbol"]: float(p["price"]) for p in self.client.get("/api/v3/ticker/price")}
                    lines = []
                    for sym, pos in list(self.positions.items()):
                        px = prices.get(sym)
                        if px is None:
                            continue
                        if px > pos["peak"]:
                            pos["peak"] = px
                        drop = (pos["peak"] - px) / pos["peak"] * 100.0
                        pnl = (px / pos["entry"] - 1.0) * 100.0
                        reason = None
                        if drop >= self.cfg["trail_pct"]:
                            reason = "recul -%.2f%% depuis sommet %.8g" % (drop, pos["peak"])
                        elif self.cfg["stop_loss"] > 0 and pnl <= -self.cfg["stop_loss"]:
                            reason = "stop-loss"
                        if reason:
                            self.close_position(sym, px, reason)
                        else:
                            lines.append("%s  entree %.6g  prix %.6g  sommet %.6g  P/L %+.2f%%%s"
                                         % (sym, pos["entry"], px, pos["peak"], pnl,
                                            " SIM" if pos["paper"] else ""))
                    self.on_positions("\n".join(lines) or "Aucune position")
                    if time.time() - last_save > 30:
                        self._save()
                        last_save = time.time()
                else:
                    self.on_positions("Aucune position")
            except Exception as e:
                self.log("Erreur suivi : %s" % e)
            self.stop_evt.wait(max(1, self.cfg["monitor_interval"]))


# --------------------------------------------------------------------------
# Interface Kivy
# --------------------------------------------------------------------------
def run_app():
    from kivy.app import App
    from kivy.clock import mainthread
    from kivy.metrics import dp
    from kivy.uix.boxlayout import BoxLayout
    from kivy.uix.gridlayout import GridLayout
    from kivy.uix.scrollview import ScrollView
    from kivy.uix.label import Label
    from kivy.uix.textinput import TextInput
    from kivy.uix.button import Button
    from kivy.uix.checkbox import CheckBox

    def wrap(lbl):
        lbl.bind(size=lambda w, s: setattr(w, "text_size", (s[0], None)))
        return lbl

    class BoomTradeApp(App):
        title = "Boom Trade"

        def build(self):
            self.cfg_file = os.path.join(self.user_data_dir, "settings.json")
            self.cfg = dict(DEFAULTS)
            try:
                with open(self.cfg_file) as f:
                    self.cfg.update(json.load(f))
            except Exception:
                pass
            self.engine = None
            self.log_lines = []

            root = BoxLayout(orientation="vertical", padding=dp(6), spacing=dp(6))
            grid = GridLayout(cols=2, size_hint_y=None, spacing=dp(4),
                              row_default_height=dp(42), row_force_default=True)
            grid.bind(minimum_height=grid.setter("height"))
            self.widgets = {}
            for key, label, kind in FIELDS:
                grid.add_widget(wrap(Label(text=label, font_size="13sp", halign="left", valign="middle")))
                if kind == "bool":
                    w = CheckBox(active=bool(self.cfg[key]))
                else:
                    w = TextInput(text=str(self.cfg[key]), multiline=False, font_size="13sp",
                                  password=(kind == "secret"),
                                  input_filter={"float": "float", "int": "int"}.get(kind))
                self.widgets[key] = (w, kind)
                grid.add_widget(w)
            sv = ScrollView(size_hint_y=0.42)
            sv.add_widget(grid)
            root.add_widget(sv)

            bar = BoxLayout(size_hint_y=None, height=dp(48), spacing=dp(6))
            for txt, cb in (("Demarrer", self.start), ("Arreter", self.stop), ("Vendre tout", self.sell_all)):
                b = Button(text=txt)
                b.bind(on_press=lambda *_a, f=cb: f())
                bar.add_widget(b)
            root.add_widget(bar)

            self.status = Label(text="Arrete", size_hint_y=None, height=dp(24), bold=True)
            root.add_widget(self.status)
            self.pos_label = wrap(Label(text="Aucune position", size_hint_y=None, height=dp(110),
                                        font_size="12sp", halign="left", valign="top"))
            root.add_widget(self.pos_label)

            self.log_label = Label(text="", size_hint_y=None, font_size="11sp", halign="left", valign="top")
            self.log_label.bind(width=lambda w, v: setattr(w, "text_size", (v, None)),
                                texture_size=lambda w, v: setattr(w, "height", v[1]))
            lsv = ScrollView(size_hint_y=0.38)
            lsv.add_widget(self.log_label)
            root.add_widget(lsv)
            return root

        def read_cfg(self):
            cfg = dict(self.cfg)
            for key, (w, kind) in self.widgets.items():
                if kind == "bool":
                    cfg[key] = bool(w.active)
                elif kind == "float":
                    cfg[key] = float(w.text or 0)
                elif kind == "int":
                    cfg[key] = int(float(w.text or 0))
                else:
                    cfg[key] = w.text.strip()
            return cfg

        def start(self):
            if self.engine and not self.engine.stop_evt.is_set():
                self.log("Deja en cours.")
                return
            try:
                cfg = self.read_cfg()
            except ValueError as e:
                self.log("Parametre invalide : %s" % e)
                return
            if not cfg["paper"] and not (cfg["api_key"] and cfg["api_secret"]):
                self.log("Cle et secret API requis hors simulation.")
                return
            self.cfg = cfg
            with open(self.cfg_file, "w") as f:
                json.dump(cfg, f)
            self.engine = Engine(cfg, self.user_data_dir, self.log, self.set_positions)
            self.engine.start()
            self.status.text = "En marche (%s)" % ("SIMULATION" if cfg["paper"] else "REEL")

        def stop(self):
            if self.engine:
                self.engine.stop()
            self.status.text = "Arrete (positions conservees)"

        def sell_all(self):
            if self.engine:
                self.engine.close_all()
            else:
                self.log("Demarrez le bot avant de vendre.")

        @mainthread
        def log(self, msg):
            self.log_lines.append(time.strftime("%H:%M:%S ") + msg)
            self.log_lines = self.log_lines[-150:]
            self.log_label.text = "\n".join(reversed(self.log_lines))

        @mainthread
        def set_positions(self, txt):
            self.pos_label.text = txt

        def on_pause(self):
            return True

        def on_stop(self):
            if self.engine:
                self.engine.stop()

    BoomTradeApp().run()


if __name__ == "__main__":
    try:
        run_app()
    except Exception:
        traceback.print_exc()
        raise
