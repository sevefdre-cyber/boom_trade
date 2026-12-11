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
# Reglages affiches dans l'application (par section)
# --------------------------------------------------------------------------
SECTIONS = [
    ("Connexion Binance", [
        ("api_key", "Clé API", "Permission Spot uniquement, jamais les retraits", "wide"),
        ("api_secret", "Clé secrète", "Stockée uniquement sur ce téléphone", "secret"),
        ("paper", "Mode simulation", "Aucun ordre réel n'est envoyé", "bool"),
        ("testnet", "Testnet Binance", "Argent fictif (testnet.binance.vision)", "bool"),
    ]),
    ("Seuils de la stratégie", [
        ("calm_range", "Amplitude max du calme (%)", "Écart haut/bas maximal pendant le calme", "float"),
        ("calm_min_h", "Durée de calme min (h)", "Nombre d'heures calmes avant la cassure", "int"),
        ("calm_max_h", "Durée de calme max (h)", "0 = illimitée", "int"),
        ("vol_spike", "Hausse de volume (%)", "Volume 1h >= moyenne du calme + X %", "float"),
        ("need_break", "Exiger la cassure", "Prix au-dessus du plus haut du calme", "bool"),
        ("max_jump", "Hausse max déjà faite (%)", "Évite d'acheter trop tard · 0 = off", "float"),
        ("use_live", "Bougie en cours", "Entrer sans attendre la clôture de l'heure", "bool"),
    ]),
    ("Filtres des jetons", [
        ("quote", "Monnaie de cotation", "Paires XXX/USDT par défaut", "str"),
        ("price_min", "Prix minimum", "0 = pas de minimum", "float"),
        ("price_max", "Prix maximum", "0 = pas de maximum", "float"),
        ("min_vol_24h", "Volume 24h minimum", "En monnaie de cotation (liquidité)", "float"),
        ("exclude", "Jetons exclus", "Ex : PEPE,SHIB (stablecoins déjà exclus)", "wide"),
    ]),
    ("Gestion du risque", [
        ("trade_amount", "Montant par trade", "En monnaie de cotation", "float"),
        ("max_positions", "Positions max", "Positions ouvertes en même temps", "int"),
        ("trail_pct", "Sortie : recul du sommet (%)", "Vente si le prix recule de X % depuis le plus haut", "float"),
        ("stop_loss", "Stop-loss fixe (%)", "Depuis le prix d'entrée · 0 = off", "float"),
        ("cooldown_h", "Pause après vente (h)", "Avant de retrader le même jeton", "int"),
    ]),
    ("Avancé", [
        ("scan_interval", "Intervalle de scan (s)", "Temps entre deux analyses du marché", "int"),
        ("monitor_interval", "Suivi des positions (s)", "Fréquence de vérification des prix", "int"),
    ]),
]


def fmt_dur(sec):
    sec = max(0, int(sec))
    h, m = sec // 3600, sec % 3600 // 60
    if h >= 24:
        return "%d j %d h" % (h // 24, h % 24)
    return "%d h %02d min" % (h, m) if h else "%d min" % m


# --------------------------------------------------------------------------
# Moteur de trading
# --------------------------------------------------------------------------
class Engine:
    def __init__(self, cfg, data_dir, log):
        self.cfg = cfg
        self.log = log
        self.paper = cfg["paper"]
        self.client = Binance(cfg["api_key"], cfg["api_secret"], cfg["testnet"])
        self.pos_file = os.path.join(data_dir, "positions.json")
        self.hist_file = os.path.join(data_dir, "history.json")
        self.lock = threading.RLock()
        self.stop_evt = threading.Event()
        self.symbols = {}
        self.symbols_ts = 0
        self.cooldown = {}
        self.last_signal = {}
        self.prices = {}
        self.running = False
        self.state = "Arrêté"
        self.scan_info = {"time": None, "cands": 0, "signals": 0, "progress": ""}
        self.positions = self._load_json(self.pos_file, {})
        self.history = self._load_json(self.hist_file, [])

    # ---- persistance
    @staticmethod
    def _load_json(path, default):
        try:
            with open(path) as f:
                return json.load(f)
        except Exception:
            return default

    def _write_json(self, path, data):
        tmp = path + ".tmp"
        with open(tmp, "w") as f:
            json.dump(data, f)
        os.replace(tmp, path)

    def _save(self):
        with self.lock:
            self._write_json(self.pos_file, self.positions)

    # ---- lecture pour l'interface
    def snapshot(self):
        with self.lock:
            return {k: dict(v) for k, v in self.positions.items()}, list(self.history)

    # ---- cycle de vie
    def start(self):
        self.stop_evt.clear()
        self.running = True
        self.state = "Démarrage…"
        threading.Thread(target=self._boot, daemon=True).start()

    def stop(self):
        self.stop_evt.set()
        self.running = False
        self.state = "Arrêté"
        self.prices = {}
        try:
            self._save()
        except Exception:
            pass
        self.log("Bot arrêté (les positions sont conservées).")

    def _boot(self):
        try:
            self.client.sync_time()
            self.load_symbols()
        except Exception as e:
            self.running = False
            self.state = "Erreur"
            self.log("Erreur au démarrage : %s" % e)
            return
        if self.stop_evt.is_set():
            return
        self.state = "En marche"
        self.log("Démarré en mode %s · %d paires surveillées" % (self.mode(), len(self.symbols)))
        threading.Thread(target=self._scan_loop, daemon=True).start()
        threading.Thread(target=self._monitor_loop, daemon=True).start()

    def mode(self):
        if self.paper:
            return "SIMULATION"
        return "TESTNET" if self.cfg["testnet"] else "RÉEL"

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
            self.scan_info["progress"] = ""
            self.stop_evt.wait(max(5, self.cfg["scan_interval"] - (time.time() - t0)))

    def scan_once(self):
        if time.time() - self.symbols_ts > 6 * 3600:
            self.client.sync_time()
            self.load_symbols()
        c = self.cfg
        if len(self.positions) >= c["max_positions"]:
            self.scan_info.update(time=time.time(), cands=0, signals=0)
            return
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

        limit = min(1000, max(int(c["calm_min_h"]), int(c["calm_max_h"]), 100) + 3)
        found = 0
        for i, sym in enumerate(cands):
            if self.stop_evt.is_set() or len(self.positions) >= c["max_positions"]:
                break
            self.scan_info["progress"] = "%d/%d" % (i + 1, len(cands))
            try:
                kl = self.client.get("/api/v3/klines", {"symbol": sym, "interval": "1h", "limit": limit})
            except Exception as e:
                self.log("%s klines : %s" % (sym, e))
                continue
            sig = analyse(kl, c)
            if sig and self.last_signal.get(sym) != sig["candle_time"]:
                self.last_signal[sym] = sig["candle_time"]
                found += 1
                self.log("SIGNAL %s : calme %d h (amplitude %.1f %%), volume +%.0f %%, prix %.8g"
                         % (sym, sig["calm_hours"], sig["calm_range"], sig["vol_pct"], sig["price"]))
                self.open_position(sym, sig)
            time.sleep(0.06)
        self.scan_info.update(time=time.time(), cands=len(cands), signals=found)

    # ---- ordres
    def open_position(self, sym, sig):
        info = self.symbols[sym]
        amt = float(self.cfg["trade_amount"])
        if amt < info["min_notional"]:
            self.log("%s : montant inférieur au minimum Binance (%.2f)" % (sym, info["min_notional"]))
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
                    self.log("%s : achat non exécuté" % sym)
                    return
                entry = float(r["cummulativeQuoteQty"]) / qty
                fee = sum(float(x["commission"]) for x in r.get("fills", [])
                          if x.get("commissionAsset") == info["base"])
                qty -= fee
        except Exception as e:
            self.log("ACHAT %s échoué : %s" % (sym, e))
            return
        with self.lock:
            self.positions[sym] = {"base": info["base"], "qty": qty, "entry": entry,
                                   "peak": entry, "opened": time.time(), "paper": self.paper}
            self._save()
        self.prices[sym] = entry
        self.log("ACHAT %s · %.8g @ %.8g%s" % (sym, qty, entry, " (SIM)" if self.paper else ""))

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
                        self.log("%s : quantité trop faible pour vendre, position retirée" % sym)
                        del self.positions[sym]
                        self._save()
                        return
                    r = self.client.post("/api/v3/order", {
                        "symbol": sym, "side": "SELL", "type": "MARKET",
                        "quantity": fmt_dec(qty), "newOrderRespType": "FULL"})
                    eq = float(r["executedQty"])
                    exit_px = float(r["cummulativeQuoteQty"]) / eq if eq else px
            except Exception as e:
                self.log("VENTE %s échouée : %s" % (sym, e))
                return
            pnl = (exit_px / pos["entry"] - 1.0) * 100.0
            self.history.append({
                "symbol": sym, "entry": pos["entry"], "exit": exit_px, "qty": pos["qty"],
                "pnl_pct": pnl, "pnl": (exit_px - pos["entry"]) * pos["qty"],
                "opened": pos["opened"], "closed": time.time(), "reason": reason,
                "paper": pos["paper"]})
            self.history = self.history[-500:]
            del self.positions[sym]
            self._save()
            try:
                self._write_json(self.hist_file, self.history)
            except Exception:
                pass
            self.cooldown[sym] = time.time() + self.cfg["cooldown_h"] * 3600
        self.log("VENTE %s @ %.8g · P/L %+.2f %% (%s)%s"
                 % (sym, exit_px, pnl, reason, " (SIM)" if pos["paper"] else ""))

    def _all_prices(self):
        return {p["symbol"]: float(p["price"]) for p in self.client.get("/api/v3/ticker/price")}

    def sell(self, symbols):
        def run():
            try:
                prices = self._all_prices()
                for sym in symbols:
                    pos = self.positions.get(sym)
                    if pos:
                        self.close_position(sym, prices.get(sym, pos["entry"]), "vente manuelle")
            except Exception as e:
                self.log("Erreur de vente : %s" % e)
        threading.Thread(target=run, daemon=True).start()

    # ---- suivi des positions (stop suiveur)
    def _monitor_loop(self):
        last_save = 0
        while not self.stop_evt.is_set():
            try:
                if self.positions:
                    prices = self._all_prices()
                    for sym, pos in list(self.positions.items()):
                        px = prices.get(sym)
                        if px is None:
                            continue
                        self.prices[sym] = px
                        if px > pos["peak"]:
                            pos["peak"] = px
                        drop = (pos["peak"] - px) / pos["peak"] * 100.0
                        pnl = (px / pos["entry"] - 1.0) * 100.0
                        reason = None
                        if drop >= self.cfg["trail_pct"]:
                            reason = "recul de %.2f %% depuis le sommet" % drop
                        elif self.cfg["stop_loss"] > 0 and pnl <= -self.cfg["stop_loss"]:
                            reason = "stop-loss"
                        if reason:
                            self.close_position(sym, px, reason)
                    if time.time() - last_save > 30:
                        self._save()
                        last_save = time.time()
            except Exception as e:
                self.log("Erreur suivi : %s" % e)
            self.stop_evt.wait(max(1, self.cfg["monitor_interval"]))


# --------------------------------------------------------------------------
# Interface (Kivy) - theme sombre
# --------------------------------------------------------------------------
C_BG = (0.043, 0.055, 0.067, 1)       # #0B0E11
C_CARD = (0.094, 0.110, 0.133, 1)     # #181C22
C_INPUT = (0.157, 0.180, 0.212, 1)    # #282E36
C_TEXT = (0.918, 0.925, 0.937, 1)     # #EAECEF
C_MUTED = (0.518, 0.557, 0.612, 1)    # #848E9C
C_ACCENT = (0.941, 0.725, 0.043, 1)   # #F0B90B
C_GREEN = (0.055, 0.796, 0.506, 1)    # #0ECB81
C_RED = (0.965, 0.275, 0.365, 1)      # #F6465D
C_WHITE = (1, 1, 1, 1)


def hexcol(c):
    return "%02x%02x%02x" % (int(c[0] * 255), int(c[1] * 255), int(c[2] * 255))


def pnl_markup(v, suffix=" %", fmt="%+.2f"):
    col = C_GREEN if v > 0 else (C_RED if v < 0 else C_MUTED)
    return "[color=%s]%s%s[/color]" % (hexcol(col), fmt % v, suffix)


def run_app():
    from kivy.app import App
    from kivy.clock import Clock, mainthread
    from kivy.core.window import Window
    from kivy.graphics import Color, RoundedRectangle
    from kivy.metrics import dp
    from kivy.properties import BooleanProperty
    from kivy.uix.anchorlayout import AnchorLayout
    from kivy.uix.behaviors import ButtonBehavior
    from kivy.uix.boxlayout import BoxLayout
    from kivy.uix.gridlayout import GridLayout
    from kivy.uix.label import Label
    from kivy.uix.screenmanager import ScreenManager, Screen, NoTransition
    from kivy.uix.scrollview import ScrollView
    from kivy.uix.textinput import TextInput
    from kivy.uix.widget import Widget

    def paint(w, color, radius=0):
        with w.canvas.before:
            col = Color(*color)
            rect = RoundedRectangle(pos=w.pos, size=w.size, radius=[radius])

        def upd(*_a):
            rect.pos = w.pos
            rect.size = w.size
        w.bind(pos=upd, size=upd)
        return col

    class Txt(Label):
        """Texte multi-ligne dont la hauteur suit le contenu."""
        def __init__(self, text="", fs=14, color=C_TEXT, bold=False, halign="left", **kw):
            super().__init__(text=text, font_size="%dsp" % fs, color=color, bold=bold,
                             halign=halign, valign="middle", markup=True, size_hint_y=None, **kw)
            self.bind(width=lambda w, v: setattr(w, "text_size", (v, None)),
                      texture_size=lambda w, v: setattr(w, "height", v[1]))

    class HLabel(Label):
        """Texte qui remplit sa zone."""
        def __init__(self, text="", fs=14, color=C_TEXT, bold=False, halign="left", **kw):
            super().__init__(text=text, font_size="%dsp" % fs, color=color, bold=bold,
                             halign=halign, valign="middle", markup=True, **kw)
            self.bind(size=lambda w, v: setattr(w, "text_size", v))

    class FlatButton(ButtonBehavior, Label):
        def __init__(self, text="", bg=C_ACCENT, fg=C_BG, height=None, fs=15, radius=None, **kw):
            if height is not None:
                kw["size_hint_y"] = None
                kw["height"] = height
            super().__init__(text=text, bold=True, font_size="%dsp" % fs, color=fg,
                             halign="center", valign="middle", **kw)
            self._bg = list(bg)
            self._col = paint(self, bg, dp(12) if radius is None else radius)
            self.bind(state=self._refresh, size=lambda w, v: setattr(w, "text_size", v))

        def set_style(self, bg=None, fg=None):
            if bg is not None:
                self._bg = list(bg)
            if fg is not None:
                self.color = fg
            self._refresh()

        def _refresh(self, *_a):
            k = 0.72 if self.state == "down" else 1.0
            b = self._bg
            self._col.rgba = (b[0] * k, b[1] * k, b[2] * k, b[3])

    class Toggle(ButtonBehavior, Label):
        active = BooleanProperty(False)

        def __init__(self, active=False, **kw):
            super().__init__(bold=True, font_size="13sp", size_hint=(None, None),
                             size=(dp(76), dp(34)), **kw)
            self._col = paint(self, C_INPUT, dp(17))
            self.bind(active=self._upd)
            self.active = bool(active)
            self._upd()

        def on_press(self):
            self.active = not self.active

        def _upd(self, *_a):
            self.text = "OUI" if self.active else "NON"
            self._col.rgba = C_GREEN if self.active else C_INPUT
            self.color = C_BG if self.active else C_MUTED

    class Field(TextInput):
        def __init__(self, **kw):
            kw.setdefault("multiline", False)
            kw.setdefault("size_hint_y", None)
            kw.setdefault("height", dp(44))
            super().__init__(background_normal="", background_active="",
                             background_color=C_INPUT, foreground_color=C_TEXT,
                             cursor_color=C_ACCENT, hint_text_color=C_MUTED,
                             font_size="15sp", padding=[dp(12), dp(12)], write_tab=False, **kw)

    class Card(BoxLayout):
        def __init__(self, bg=C_CARD, **kw):
            kw.setdefault("orientation", "vertical")
            kw.setdefault("padding", dp(14))
            kw.setdefault("spacing", dp(8))
            super().__init__(size_hint_y=None, **kw)
            self.bind(minimum_height=self.setter("height"))
            paint(self, bg, dp(14))

    def row(height, **kw):
        return BoxLayout(size_hint_y=None, height=height, spacing=dp(8), **kw)

    def vbox(**kw):
        b = BoxLayout(orientation="vertical", size_hint_y=None, **kw)
        b.bind(minimum_height=b.setter("height"))
        return b

    def section_title(text, action=None, action_text=""):
        r = row(dp(34))
        r.add_widget(HLabel(text, 16, C_TEXT, bold=True))
        if action:
            b = FlatButton(action_text, bg=C_INPUT, fg=C_ACCENT, fs=13,
                           size_hint_x=None, width=dp(110), radius=dp(10))
            b.bind(on_release=lambda *_a: action())
            r.add_widget(b)
        return r

    class BoomTradeApp(App):
        title = "Boom Trade"

        # ------------------------------------------------------------ construction
        def build(self):
            Window.clearcolor = C_BG
            Window.softinput_mode = "below_target"
            Window.bind(on_keyboard=self._on_key)
            self.cfg_file = os.path.join(self.user_data_dir, "settings.json")
            self.cfg = dict(DEFAULTS)
            try:
                with open(self.cfg_file) as f:
                    self.cfg.update(json.load(f))
            except Exception:
                pass
            self.log_lines = []
            self.engine = Engine(self.cfg, self.user_data_dir, self.log)
            self._pos_keys = None
            self._hist_len = -1
            self._confirm = {}
            self.pos_widgets = {}

            root = BoxLayout(orientation="vertical")

            # En-tete
            head = BoxLayout(size_hint_y=None, height=dp(60), padding=[dp(16), dp(10)], spacing=dp(8))
            paint(head, C_CARD)
            head.add_widget(HLabel("[b]BOOM[/b] TRADE", 21, C_ACCENT))
            self.badge = HLabel("SIMULATION", 12, C_ACCENT, bold=True, halign="center",
                                size_hint_x=None, width=dp(100))
            paint(self.badge, C_INPUT, dp(10))
            head.add_widget(self.badge)
            self.head_state = HLabel("", 13, C_MUTED, halign="right", size_hint_x=None, width=dp(105))
            head.add_widget(self.head_state)
            root.add_widget(head)

            # Pages
            self.sm = ScreenManager(transition=NoTransition())
            self.pages = {}
            for name in ("home", "positions", "settings", "journal"):
                scr = Screen(name=name)
                sv = ScrollView(do_scroll_x=False, bar_width=dp(3), bar_color=C_ACCENT,
                                scroll_type=["bars", "content"])
                box = vbox(padding=dp(12), spacing=dp(12))
                sv.add_widget(box)
                scr.add_widget(sv)
                self.sm.add_widget(scr)
                self.pages[name] = box
            root.add_widget(self.sm)

            # Barre de navigation
            nav = BoxLayout(size_hint_y=None, height=dp(64), padding=dp(6), spacing=dp(6))
            paint(nav, C_CARD)
            self.nav_btns = {}
            for name, label in (("home", "Accueil"), ("positions", "Positions"),
                                ("settings", "Réglages"), ("journal", "Journal")):
                b = FlatButton(label, bg=C_CARD, fg=C_MUTED, fs=14)
                b.bind(on_release=lambda *_a, n=name: self.go(n))
                nav.add_widget(b)
                self.nav_btns[name] = b
            root.add_widget(nav)

            self.build_home()
            self.build_positions()
            self.build_settings()
            self.build_journal()
            self.go("home")
            Clock.schedule_interval(self.refresh, 1.0)
            return root

        def go(self, name):
            self.sm.current = name
            for n, b in self.nav_btns.items():
                if n == name:
                    b.set_style(bg=C_INPUT, fg=C_ACCENT)
                else:
                    b.set_style(bg=C_CARD, fg=C_MUTED)
            self.refresh()

        def _on_key(self, _win, key, *_a):
            if key == 27 and self.sm.current != "home":   # bouton retour Android
                self.go("home")
                return True
            return False

        # ------------------------------------------------------------ accueil
        def build_home(self):
            p = self.pages["home"]

            card = Card()
            self.btn_run = FlatButton("DÉMARRER LE BOT", bg=C_GREEN, fg=C_BG, height=dp(58), fs=17)
            self.btn_run.bind(on_release=lambda *_a: self.toggle_run())
            card.add_widget(self.btn_run)
            self.lbl_info = Txt("", 13, C_MUTED)
            card.add_widget(self.lbl_info)
            p.add_widget(card)

            grid = GridLayout(cols=2, spacing=dp(10), size_hint_y=None)
            grid.bind(minimum_height=grid.setter("height"))
            self.stat = {}
            for key, title in (("realized", "P/L réalisé"), ("open", "P/L en cours"),
                               ("pos", "Positions ouvertes"), ("win", "Taux de réussite")):
                sc = Card(spacing=dp(4), padding=dp(14))
                sc.add_widget(Txt(title, 12, C_MUTED))
                v = Txt("-", 21, C_TEXT, bold=True)
                sc.add_widget(v)
                self.stat[key] = v
                grid.add_widget(sc)
            p.add_widget(grid)

            card = Card()
            card.add_widget(section_title("Positions actives", lambda: self.go("positions"), "Voir tout"))
            self.home_pos = vbox(spacing=dp(6))
            card.add_widget(self.home_pos)
            p.add_widget(card)

            card = Card()
            card.add_widget(section_title("Stratégie active", lambda: self.go("settings"), "Modifier"))
            self.lbl_strategy = Txt("", 13, C_TEXT)
            card.add_widget(self.lbl_strategy)
            p.add_widget(card)

            self.btn_sell_all = FlatButton("VENDRE TOUTES LES POSITIONS", bg=C_CARD, fg=C_RED,
                                           height=dp(50), fs=14)
            self.btn_sell_all.bind(on_release=lambda *_a: self.ask_sell(
                "__all__", self.btn_sell_all, "VENDRE TOUTES LES POSITIONS"))
            p.add_widget(self.btn_sell_all)

        # ------------------------------------------------------------ positions
        def build_positions(self):
            p = self.pages["positions"]
            self.lbl_pos_title = Txt("Positions actives", 18, C_TEXT, bold=True)
            p.add_widget(self.lbl_pos_title)
            self.pos_list = vbox(spacing=dp(10))
            p.add_widget(self.pos_list)
            p.add_widget(Widget(size_hint_y=None, height=dp(4)))
            p.add_widget(Txt("Historique des trades", 18, C_TEXT, bold=True))
            self.hist_card = Card(spacing=dp(4))
            p.add_widget(self.hist_card)

        def rebuild_positions(self, positions):
            self.pos_list.clear_widgets()
            self.pos_widgets = {}
            if not positions:
                c = Card()
                c.add_widget(Txt("Aucune position ouverte. Le bot achète automatiquement dès qu'un "
                                 "jeton sort de sa phase de calme avec un pic de volume.", 13, C_MUTED))
                self.pos_list.add_widget(c)
                return
            for sym in sorted(positions):
                pos = positions[sym]
                c = Card(spacing=dp(6))
                r = row(dp(32))
                tag = ("  [size=12sp][color=%s]SIMULATION[/color][/size]" % hexcol(C_MUTED)) if pos["paper"] else ""
                r.add_widget(HLabel("[b]%s[/b]%s" % (sym, tag), 18))
                w_pnl = HLabel("", 18, bold=True, halign="right", size_hint_x=None, width=dp(110))
                r.add_widget(w_pnl)
                c.add_widget(r)
                g = GridLayout(cols=2, size_hint_y=None, row_force_default=True,
                               row_default_height=dp(24), height=dp(72))
                cells = [HLabel("", 13, C_MUTED) for _ in range(6)]
                for x in cells:
                    g.add_widget(x)
                c.add_widget(g)
                b = FlatButton("Vendre maintenant", bg=C_INPUT, fg=C_RED, height=dp(42), fs=14)
                b.bind(on_release=lambda btn, s=sym: self.ask_sell(s, btn, "Vendre maintenant"))
                c.add_widget(b)
                self.pos_list.add_widget(c)
                self.pos_widgets[sym] = (w_pnl, cells)

        def update_positions(self, positions):
            trail = self.cfg["trail_pct"]
            white = hexcol(C_TEXT)
            for sym, (w_pnl, cells) in self.pos_widgets.items():
                pos = positions.get(sym)
                if not pos:
                    continue
                px = self.engine.prices.get(sym) if self.engine.running else None
                ref = px if px else pos["entry"]
                w_pnl.text = pnl_markup((px / pos["entry"] - 1) * 100) if px else "--"
                stop = pos["peak"] * (1 - trail / 100.0)
                if self.cfg["stop_loss"] > 0:
                    stop = max(stop, pos["entry"] * (1 - self.cfg["stop_loss"] / 100.0))
                vals = ["Entrée  [color=%s]%.6g[/color]" % (white, pos["entry"]),
                        "Prix  [color=%s]%s[/color]" % (white, ("%.6g" % px) if px else "--"),
                        "Sommet  [color=%s]%.6g[/color]" % (white, pos["peak"]),
                        "Sortie si <  [color=%s]%.6g[/color]" % (hexcol(C_ACCENT), stop),
                        "Montant  [color=%s]%.2f[/color]" % (white, ref * pos["qty"]),
                        "Depuis  [color=%s]%s[/color]" % (white, fmt_dur(time.time() - pos["opened"]))]
                for w, t in zip(cells, vals):
                    w.text = t

        def rebuild_history(self, history):
            self.hist_card.clear_widgets()
            if not history:
                self.hist_card.add_widget(Txt("Aucun trade clôturé pour l'instant.", 13, C_MUTED))
                return
            for h in reversed(history[-40:]):
                r = row(dp(44))
                left = "[b]%s[/b]\n[size=11sp][color=%s]%s · %s[/color][/size]" % (
                    h["symbol"], hexcol(C_MUTED),
                    time.strftime("%d/%m %H:%M", time.localtime(h["closed"])), h["reason"])
                r.add_widget(HLabel(left, 14))
                right = "%s\n[size=11sp]%s[/size]" % (
                    pnl_markup(h["pnl_pct"]), pnl_markup(h["pnl"], " " + self.cfg["quote"], "%+.2f"))
                r.add_widget(HLabel(right, 14, halign="right", size_hint_x=None, width=dp(120)))
                self.hist_card.add_widget(r)

        # ------------------------------------------------------------ reglages
        def build_settings(self):
            p = self.pages["settings"]
            self.inputs = {}
            p.add_widget(Txt("Réglages", 20, C_TEXT, bold=True))
            for title, fields in SECTIONS:
                card = Card(spacing=dp(10))
                card.add_widget(Txt(title.upper(), 12, C_ACCENT, bold=True))
                for key, label, hint, kind in fields:
                    if kind in ("wide", "secret"):
                        box = vbox(spacing=dp(4))
                        box.add_widget(Txt(label, 14))
                        box.add_widget(Txt(hint, 11, C_MUTED))
                        w = Field(text=str(self.cfg[key]), password=(kind == "secret"))
                        box.add_widget(w)
                        card.add_widget(box)
                    else:
                        r = row(dp(58))
                        left = BoxLayout(orientation="vertical")
                        left.add_widget(HLabel(label, 14))
                        left.add_widget(HLabel(hint, 11, C_MUTED))
                        r.add_widget(left)
                        anchor = AnchorLayout(size_hint_x=None, width=dp(110),
                                              anchor_x="right", anchor_y="center")
                        if kind == "bool":
                            w = Toggle(active=self.cfg[key])
                        else:
                            w = Field(text=str(self.cfg[key]), halign="right",
                                      input_filter={"float": "float", "int": "int"}.get(kind))
                        anchor.add_widget(w)
                        r.add_widget(anchor)
                        card.add_widget(r)
                    self.inputs[key] = (w, kind)
                p.add_widget(card)
            b = FlatButton("ENREGISTRER LES RÉGLAGES", bg=C_ACCENT, fg=C_BG, height=dp(54), fs=15)
            b.bind(on_release=lambda *_a: self.save_settings())
            p.add_widget(b)
            self.lbl_saved = Txt("Les seuils et filtres s'appliquent immédiatement. La clé API et le mode "
                                 "(simulation / réel) s'appliquent au prochain démarrage du bot.", 12, C_MUTED)
            p.add_widget(self.lbl_saved)

        def read_cfg(self):
            cfg = dict(self.cfg)
            for key, (w, kind) in self.inputs.items():
                if kind == "bool":
                    cfg[key] = bool(w.active)
                elif kind == "float":
                    cfg[key] = float(w.text.replace(",", ".") or 0)
                elif kind == "int":
                    cfg[key] = int(float(w.text or 0))
                else:
                    cfg[key] = w.text.strip()
            if cfg["trail_pct"] <= 0 or cfg["trade_amount"] <= 0 or cfg["max_positions"] < 1:
                raise ValueError("recul, montant et positions max doivent être supérieurs à 0")
            return cfg

        def save_settings(self, quiet=False):
            try:
                cfg = self.read_cfg()
            except ValueError as e:
                self.lbl_saved.text = "[color=%s]Valeur invalide : %s[/color]" % (hexcol(C_RED), e)
                return False
            filters_changed = cfg["quote"] != self.cfg["quote"] or cfg["exclude"] != self.cfg["exclude"]
            self.cfg.update(cfg)            # partage avec le moteur : effet immediat
            if filters_changed:
                self.engine.symbols_ts = 0  # recharge la liste des jetons au prochain scan
            try:
                with open(self.cfg_file, "w") as f:
                    json.dump(self.cfg, f)
            except Exception as e:
                self.log("Erreur : impossible d'enregistrer les réglages (%s)" % e)
            if not quiet:
                self.lbl_saved.text = "[color=%s]Réglages enregistrés à %s.[/color]" % (
                    hexcol(C_GREEN), time.strftime("%H:%M:%S"))
            self.refresh()
            return True

        # ------------------------------------------------------------ journal
        def build_journal(self):
            p = self.pages["journal"]
            p.add_widget(section_title("Journal d'activité", self.clear_log, "Effacer"))
            card = Card()
            self.log_label = Txt("Aucune activité.", 12, C_TEXT)
            card.add_widget(self.log_label)
            p.add_widget(card)

        def clear_log(self):
            self.log_lines = []
            self.log_label.text = "Aucune activité."

        @mainthread
        def log(self, msg):
            if msg.startswith("ACHAT"):
                msg = "[color=%s]%s[/color]" % (hexcol(C_GREEN), msg)
            elif msg.startswith("VENTE"):
                msg = "[color=%s]%s[/color]" % (hexcol(C_ACCENT), msg)
            elif "rreur" in msg or "chou" in msg:
                msg = "[color=%s]%s[/color]" % (hexcol(C_RED), msg)
            self.log_lines.append("[color=%s]%s[/color]  %s" % (hexcol(C_MUTED), time.strftime("%H:%M:%S"), msg))
            self.log_lines = self.log_lines[-150:]
            self.log_label.text = "\n".join(reversed(self.log_lines))

        # ------------------------------------------------------------ actions
        def toggle_run(self):
            if self.engine.running:
                self.engine.stop()
                self.refresh()
                return
            if not self.save_settings(quiet=True):
                self.go("settings")
                return
            if not self.cfg["paper"] and not (self.cfg["api_key"] and self.cfg["api_secret"]):
                self.log("Erreur : clé et secret API requis hors simulation.")
                self.lbl_saved.text = ("[color=%s]Renseignez la clé et le secret API, ou activez le mode "
                                       "simulation.[/color]" % hexcol(C_RED))
                self.go("settings")
                return
            self.engine = Engine(self.cfg, self.user_data_dir, self.log)
            self._pos_keys = None
            self._hist_len = -1
            self.engine.start()
            self.refresh()

        def ask_sell(self, target, button, label):
            """Double appui pour confirmer une vente."""
            now = time.time()
            if self._confirm.get(target, 0) > now:
                self._confirm.pop(target, None)
                button.text = label
                if not self.engine.running:
                    self.log("Erreur : démarrez le bot pour vendre.")
                    return
                syms = list(self.engine.positions) if target == "__all__" else [target]
                if syms:
                    self.engine.sell(syms)
                return
            self._confirm[target] = now + 3
            button.text = "Appuyez encore pour confirmer"

            def reset(_dt):
                if self._confirm.get(target, 0) <= time.time():
                    button.text = label
            Clock.schedule_once(reset, 3.1)

        # ------------------------------------------------------------ rafraichissement
        def refresh(self, *_a):
            e = self.engine
            c = self.cfg
            positions, history = e.snapshot()
            running = e.running

            # en-tete + bouton principal
            self.badge.text = e.mode() if running else ("SIMULATION" if c["paper"] else
                                                        ("TESTNET" if c["testnet"] else "RÉEL"))
            if e.state == "En marche":
                dot = C_GREEN
            elif e.state == "Erreur":
                dot = C_RED
            else:
                dot = C_ACCENT if running else C_MUTED
            self.head_state.text = "[color=%s]•[/color] %s" % (hexcol(dot), e.state)
            if running:
                self.btn_run.text = "ARRÊTER LE BOT"
                self.btn_run.set_style(bg=C_RED, fg=C_WHITE)
            else:
                self.btn_run.text = "DÉMARRER LE BOT"
                self.btn_run.set_style(bg=C_GREEN, fg=C_BG)

            si = e.scan_info
            if running and e.state == "En marche":
                parts = ["%d paires surveillées" % len(e.symbols)]
                if si["progress"]:
                    parts.append("analyse en cours %s" % si["progress"])
                elif si["time"]:
                    parts.append("dernier scan %s · %d filtrées · %d signal(s)" % (
                        time.strftime("%H:%M:%S", time.localtime(si["time"])), si["cands"], si["signals"]))
                self.lbl_info.text = " · ".join(parts)
            elif running:
                self.lbl_info.text = "Connexion à Binance…"
            else:
                self.lbl_info.text = "Le bot est arrêté. Appuyez sur Démarrer pour surveiller le marché."

            # statistiques
            realized = sum(h["pnl"] for h in history)
            wins = sum(1 for h in history if h["pnl"] > 0)
            open_pnl = 0.0
            for sym, pos in positions.items():
                px = e.prices.get(sym)
                if px:
                    open_pnl += (px - pos["entry"]) * pos["qty"]
            q = c["quote"]
            self.stat["realized"].text = pnl_markup(realized, " " + q, "%+.2f")
            self.stat["open"].text = pnl_markup(open_pnl, " " + q, "%+.2f") if (running and positions) else "-"
            self.stat["pos"].text = "%d / %d" % (len(positions), c["max_positions"])
            if history:
                self.stat["win"].text = "%d %%  [size=12sp][color=%s](%d trades)[/color][/size]" % (
                    100 * wins / len(history), hexcol(C_MUTED), len(history))
            else:
                self.stat["win"].text = "-"

            # apercu des positions (accueil)
            self.home_pos.clear_widgets()
            if not positions:
                self.home_pos.add_widget(Txt("Aucune position ouverte.", 13, C_MUTED))
            for sym in sorted(positions)[:5]:
                pos = positions[sym]
                px = e.prices.get(sym) if running else None
                r = row(dp(30))
                r.add_widget(HLabel("[b]%s[/b]" % sym, 14))
                r.add_widget(HLabel(pnl_markup((px / pos["entry"] - 1) * 100) if px else "--",
                                    14, halign="right", bold=True))
                self.home_pos.add_widget(r)

            # resume de la strategie
            if c["calm_max_h"] > 0:
                calm = "%d h à %d h" % (c["calm_min_h"], c["calm_max_h"])
            else:
                calm = "%d h minimum" % c["calm_min_h"]
            prix = ""
            if c["price_min"] > 0 or c["price_max"] > 0:
                prix = "\nFiltre prix : %s à %s" % (
                    ("%g" % c["price_min"]) if c["price_min"] > 0 else "0",
                    ("%g" % c["price_max"]) if c["price_max"] > 0 else "illimité")
            self.lbl_strategy.text = (
                "Calme : %s, amplitude <= %g %%\n"
                "Entrée : volume 1h >= +%g %%%s\n"
                "Sortie : recul de %g %% depuis le sommet%s\n"
                "Mise : %g %s · %d positions max%s"
                % (calm, c["calm_range"], c["vol_spike"],
                   " avec cassure du haut" if c["need_break"] else "",
                   c["trail_pct"], (" · stop-loss %g %%" % c["stop_loss"]) if c["stop_loss"] > 0 else "",
                   c["trade_amount"], q, c["max_positions"], prix))

            # page positions
            keys = tuple(sorted(positions))
            if keys != self._pos_keys:
                self._pos_keys = keys
                self.rebuild_positions(positions)
            self.lbl_pos_title.text = "Positions actives (%d)" % len(positions)
            self.update_positions(positions)
            if len(history) != self._hist_len:
                self._hist_len = len(history)
                self.rebuild_history(history)

        def on_pause(self):
            return True

        def on_stop(self):
            if self.engine.running:
                self.engine.stop()

    BoomTradeApp().run()


if __name__ == "__main__":
    try:
        run_app()
    except Exception:
        traceback.print_exc()
        raise
