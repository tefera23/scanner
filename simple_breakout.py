#!/usr/bin/env python3
"""simple_breakout: quality-filtered breakout scanner for Binance USDT-M perpetual COINS.

    python simple_breakout.py

What it does
  1. Takes the last *closed* candle of every coin perpetual.
  2. Raw breakout: it closed above the highest high (bullish) or below the lowest low
     (bearish) of the prior BREAK_BARS candles.
  3. Keeps only the breakouts that pass every filter you have switched ON (USE_* below):
        RVOL           volume of the breakout candle vs the average of the prior 20
        CLOSE LOCATION where the candle closed inside its own high-low range
        BREAKOUT SIZE  how far past the level it closed, measured in ATRs
        BODY RATIO     directional candle body as a share of its range (rejects dojis/wicks)
        OI             open-interest change during the candle, in multiples of the coin's own norm
  4. Adds a funding-rate column and a POSITIONING FLAG (information only, never a filter):
     breakout direction + OI change + funding -> a short label, see FLAGS below.
  5. Ranks survivors by score = weighted mean of percentile ranks (0-100) of the factors that
     are ON (breakout size, RVOL, close location, OI), measured against that day's raw
     breakouts on the same side.
  6. Prints the top N per side and saves ONE csv with every raw breakout (both sides),
     with a Passed flag.
  7. Optionally sends the NEW passing signals to Telegram (never the same signal twice).

CONTRACT_GROUPS chooses which kinds of contract are scanned, using the finer categories:
COIN (= COIN_NON_ALPHA + ALPHA), COIN_NON_ALPHA, ALPHA, TRADFI, CRYPTO_INDEX, PREMARKET,
UNKNOWN, or ALL, in any combination. Every feature and group is a setting at the top of the file.
Install: python -m pip install -U ccxt   (no keys needed)
All thresholds are starting guesses, NOT validated values.
"""

import asyncio
import csv
import html
import json
import math
import os
import re
import shutil
import sys
import textwrap
from bisect import bisect_left, bisect_right
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

import ccxt.async_support as ccxt

# ========================= CONFIGURATION ================================
TIMEFRAME = "1h"
TOP_N = 5
MAX_CONCURRENT_REQUESTS = 8
MAX_RETRIES = 3
CLOSE_GRACE_SECONDS = 12
OUTPUT_DIR = "simple_breakout_results"

# --- which contracts to scan (any combination) ---
#   COIN            every coin perpetual: COIN_NON_ALPHA + ALPHA
#   COIN_NON_ALPHA  coin perpetuals without the Alpha tag
#   ALPHA           coin perpetuals tagged Alpha
#   TRADFI          equity-linked / TradFi perpetuals
#   CRYPTO_INDEX    crypto index contracts (underlying INDEX + CRYPTO tag)
#   PREMARKET       pre-market contracts
#   UNKNOWN         anything the metadata does not classify
#   ALL             everything above
CONTRACT_GROUPS = ("COIN",)
EXCLUDE_BASES = {"USDC", "USDT", "FDUSD", "TUSD", "USDP", "DAI"}   # stablecoin bases are never scanned
VALID_GROUPS = {"COIN", "COIN_NON_ALPHA", "ALPHA", "TRADFI", "CRYPTO_INDEX",
                "PREMARKET", "UNKNOWN", "ALL"}

# --- signal definition ---
BREAK_BARS = 20          # level = highest high / lowest low of the prior N bars (1 = previous candle)
LOOKBACK_BARS = 60       # bars fetched per symbol (must stay below 97 so the request weight stays 1)
MIN_HISTORY_BARS = 30    # contiguous bars required before the signal bar
ATR_BARS = 14
VOL_BARS = 20

# --- features: each one can be switched on/off; thresholds are starting guesses ---
USE_RVOL = True
MIN_RVOL = 1.5               # breakout-bar volume / mean volume of prior VOL_BARS

USE_CLOSE_LOC = True
MIN_CLOSE_LOC = 0.70         # close within top 30% (bull) / bottom 30% (bear) of its own range

USE_BREAKOUT_SIZE = True
MIN_BREAKOUT_ATR = 0.10      # close must clear the level by at least this many ATRs

USE_BODY_RATIO = True
MIN_BODY_RATIO = 0.50        # (close-open) / range in the breakout direction; wrong-colour candles
                             # score negative and fail

USE_OI = True
MIN_OI_X = 1.0               # OI growth during the breakout candle, in multiples of this coin's
                             # typical OI change (see below). 1.0 = as big as usual, 3.0 = 3x.
OI_BASELINE_BARS = 48        # "typical" = mean |OI change per candle| over this many prior candles
OI_MIN_BASELINE = 10         # need at least this many valid prior candles, else OI = n/a
# How the OI filter works: OI change of the breakout candle (close vs open, in contracts) is
# divided by the coin's own typical per-candle OI change, so BTC and a small coin are judged
# on their own scale. Only growth counts (same rule for both sides: new positions opened).
# Needs one request per raw breakout; Binance keeps only 30 days of OI history (live scans only).

# --- funding / positioning flag (information only: it never removes a breakout) ---
SHOW_FUNDING_FLAG = True
FUNDING_CROWDED_PCT = 0.03   # |funding| at or above this (% per 8h) = crowded side. Binance's
                             # neutral baseline is 0.01 % per 8h, so 0.03 = three times baseline
OI_FLAG_X = 0.5              # OI counts as "up" / "down" at +/- this many typical moves (OI x)
# FLAGS (price direction = breakout direction):
#   bullish: fresh-longs     OI up, funding neutral        new buyers, no long crowd
#            crowded-longs   OI up, funding >= +crowded    leveraged trend, fragile
#            short-squeeze   OI up, funding <= -crowded    shorts paying and getting squeezed
#            short-covering  OI down                       rally from closing shorts, weak
#   bearish: fresh-shorts    OI up, funding neutral        new sellers, no short crowd
#            trapped-longs   OI up, funding >= +crowded    longs adding into a drop
#            crowded-shorts  OI up, funding <= -crowded    short crowd, squeeze risk against it
#            long-flush      OI down                       longs closing / liquidated
#   either:  oi-flat (OI change inside +/-OI_FLAG_X), n/a (OI or funding unavailable)
# These are readings of positioning, NOT validated rules.

# --- ranking score (0-100) ---
# Each factor that is ON (breakout size, RVOL, close location, and OI when USE_OI is on) becomes a
# percentile rank among ALL of this scan's raw breakouts on the SAME side. Score = weighted mean of
# those percentiles: "stronger than X% of today's breakouts". Ranks need no caps, since a blow-off
# bar can only ever be "best of the day". Ties share the average rank; a missing OI counts as 0.
# Set a weight to 0 to leave a factor out of the score.
SCORE_WEIGHTS = {"size": 1.0, "rvol": 1.0, "loc": 1.0, "oi": 1.0}

# --- open interest fetch ---
OI_TRIES = 3             # Binance publishes the closing OI point a little after the bar closes,
OI_RETRY_SECONDS = 5     # so the fetch retries a few times before giving up ("n/a")

# --- Telegram alerts: only NEW passing signals, never the same signal twice ---
TELEGRAM_ENABLED = False
TELEGRAM_BOT_TOKEN = ""          # better: leave empty and set the TELEGRAM_BOT_TOKEN env variable
TELEGRAM_CHAT_ID = ""            # or the TELEGRAM_CHAT_ID env variable
ALERT_COOLDOWN_BARS = 3          # a symbol+direction alerted on candle t is not alerted again until
                                 # candle t+N (1 = only de-duplicate the same candle, e.g. a re-run)
ALERT_STATE_FILE = "alerts_sent.json"   # lives inside OUTPUT_DIR; delete it to reset
ALERT_DRY_RUN = False            # True = print the message instead of sending, remember nothing
# ========================================================================

TIMEFRAME_MS = {
    "1m": 60_000, "3m": 180_000, "5m": 300_000,
    "15m": 900_000, "30m": 1_800_000,
    "1h": 3_600_000, "2h": 7_200_000, "4h": 14_400_000,
    "6h": 21_600_000, "8h": 28_800_000, "12h": 43_200_000,
    "1d": 86_400_000,
}
OI_PERIODS = {"5m", "15m", "30m", "1h", "2h", "4h", "6h", "12h", "1d"}  # Binance OI history

CSV_COLUMNS = [
    "Symbol", "Bucket", "Direction", "Passed", "Score", "Timeframe", "Candle open UTC",
    "Candle close UTC", "Close", "Level", "Last price", "Holding", "Breakout %",
    "Breakout/ATR", "RVOL", "Close loc", "Body ratio", "OI %", "OI x", "Funding %/8h", "Flag",
]


# ----------------------------- helpers ----------------------------------
def fmt_utc(timestamp_ms):
    return datetime.fromtimestamp(timestamp_ms / 1000, tz=timezone.utc).strftime(
        "%Y-%m-%d %H:%M UTC"
    )


def last_closed_candle_open(now_ms, interval_ms, grace_seconds):
    safe_now_ms = now_ms - grace_seconds * 1000
    return (safe_now_ms // interval_ms - 1) * interval_ms


def parse_bars(candles):
    """Sanitise raw OHLCV rows -> {ts: (ts, open, high, low, close, volume)}."""
    bars = {}
    for bar in candles or []:
        try:
            if len(bar) < 6:
                continue
            ts = int(bar[0])
            o, h, l, c, v = (float(x) for x in bar[1:6])
            if not all(math.isfinite(x) for x in (o, h, l, c, v)):
                continue
            if min(o, h, l, c) <= 0 or v < 0:
                continue
            if l > min(o, c) or h < max(o, c):
                continue
            bars[ts] = (ts, o, h, l, c, v)
        except (ValueError, TypeError, OverflowError):
            continue
    return bars


def contiguous_series(bars, target_open_ms, interval_ms, max_len):
    """Gap-free run of bars ending at the target bar, oldest first."""
    series = []
    ts = target_open_ms
    while len(series) < max_len and ts in bars:
        series.append(bars[ts])
        ts -= interval_ms
    series.reverse()
    return series


def market_tags(market):
    """Underlying labels Binance gives a contract, e.g. ['COIN', 'Layer-1']."""
    info = market.get("info") or {}
    tags = []
    if info.get("underlyingType"):
        tags.append(str(info["underlyingType"]))
    sub = info.get("underlyingSubType")
    if isinstance(sub, (list, tuple)):
        tags.extend(str(x) for x in sub if x)
    elif sub:
        tags.append(str(sub))
    return tags


def bucket_of(m):
    """Category from Binance's contract metadata: TRADFI, CRYPTO_INDEX, PREMARKET, ALPHA,
    COIN_NON_ALPHA or UNKNOWN. (COIN is a selector covering ALPHA + COIN_NON_ALPHA, see
    group_matches.)"""
    info = m.get("info") or {}
    raw = str(info.get("underlyingType", "")).upper()
    contract = str(info.get("contractType", "")).upper()
    tags = {t.upper() for t in market_tags(m)}
    if contract == "TRADIFI_PERPETUAL" or tags & {"TRADFI", "TRADIFI"}:
        return "TRADFI"
    if raw == "INDEX" and "CRYPTO" in tags:
        return "CRYPTO_INDEX"
    if raw == "PREMARKET":
        return "PREMARKET"
    if raw == "COIN":
        return "ALPHA" if "ALPHA" in tags else "COIN_NON_ALPHA"
    return "UNKNOWN"


def group_matches(category, selected):
    """True if a contract's category is covered by CONTRACT_GROUPS. 'COIN' includes ALPHA."""
    selected = {x.upper() for x in selected}
    if "ALL" in selected:
        return True
    if "COIN" in selected:
        selected |= {"COIN_NON_ALPHA", "ALPHA"}
    return category in selected


# ------------------------- signal features ------------------------------
def features(series, break_bars):
    """Evaluate the LAST bar of a contiguous series. Level, ATR and volume use only
    earlier bars (no look-ahead). Returns a dict, or None if there is no breakout
    (or the symbol is dead: zero ATR / zero volume)."""
    n = len(series)
    if n < max(break_bars, ATR_BARS + 1, VOL_BARS) + 1:
        return None
    _, o, h, l, c, v = series[-1]

    prior = series[-1 - break_bars:-1]
    level_high = max(b[2] for b in prior)
    level_low = min(b[3] for b in prior)
    if c > level_high:
        side, level = 1, level_high
        pct = (c / level - 1.0) * 100.0
        dist = c - level
        loc_num = c - l
        body_num = c - o
    elif c < level_low:
        side, level = -1, level_low
        pct = (1.0 - c / level) * 100.0
        dist = level - c
        loc_num = h - c
        body_num = o - c
    else:
        return None

    rng = h - l
    close_loc = loc_num / rng if rng > 0 else 0.0
    body_ratio = body_num / rng if rng > 0 else 0.0

    trs = []
    for k in range(n - 1 - ATR_BARS, n - 1):
        bh, bl = series[k][2], series[k][3]
        pc = series[k - 1][4]
        trs.append(max(bh - bl, abs(bh - pc), abs(bl - pc)))
    atr = sum(trs) / len(trs)
    if atr <= 0:
        return None

    vols = series[-1 - VOL_BARS:-1]
    mean_v = sum(b[5] for b in vols) / len(vols)
    if mean_v <= 0:
        return None

    return {
        "side": side, "level": level, "close": c, "pct": pct,
        "atr_mult": dist / atr, "rvol": v / mean_v, "close_loc": close_loc,
        "body_ratio": body_ratio,
    }


def passes_price_filters(f):
    """The kline-based filters that are switched ON (OI is checked separately)."""
    if USE_RVOL and f["rvol"] < MIN_RVOL:
        return False
    if USE_CLOSE_LOC and f["close_loc"] < MIN_CLOSE_LOC:
        return False
    if USE_BREAKOUT_SIZE and f["atr_mult"] < MIN_BREAKOUT_ATR:
        return False
    if USE_BODY_RATIO and f["body_ratio"] < MIN_BODY_RATIO:
        return False
    return True


def passes_oi(oi_x):
    return oi_x is not None and oi_x >= MIN_OI_X


def percentile_ranks(values):
    """Percentile rank (0-100) of every value within the list; ties share the average rank;
    None counts as 0."""
    ok = sorted(v for v in values if v is not None)
    n = len(ok)
    out = []
    for v in values:
        if v is None or n == 0:
            out.append(0.0)
        else:
            lo, hi = bisect_left(ok, v), bisect_right(ok, v)
            out.append(100.0 * (lo + 0.5 * (hi - lo)) / n)
    return out


def score_factors():
    """(weight name, record column) of every factor that is switched ON."""
    factors = []
    if USE_BREAKOUT_SIZE:
        factors.append(("size", "Breakout/ATR"))
    if USE_RVOL:
        factors.append(("rvol", "RVOL"))
    if USE_CLOSE_LOC:
        factors.append(("loc", "Close loc"))
    if USE_OI:
        factors.append(("oi", "OI x"))
    return factors or [("pct", "Breakout %")]     # nothing ON -> raw breakout %


def assign_scores(rows):
    """Fill r['Score'] (0-100) for every raw breakout, ranking each side against itself.
    Call after the OI step so OI x is available."""
    for side in (1, -1):
        group = [r for r in rows if r["_side"] == side]
        if not group:
            continue
        total, weight_sum = [0.0] * len(group), 0.0
        for name, column in score_factors():
            w = SCORE_WEIGHTS.get(name, 1.0)
            if w <= 0:
                continue
            ranks = percentile_ranks([r[column] for r in group])
            total = [t + w * p for t, p in zip(total, ranks)]
            weight_sum += w
        for r, t in zip(group, total):
            r["Score"] = t / weight_sum if weight_sum else 0.0


def positioning_flag(side, oi_x, funding_pct):
    """Short label combining breakout side (+1/-1), OI change (x typical) and funding (% per 8h)."""
    if oi_x is None or funding_pct is None:
        return "n/a"
    if oi_x <= -OI_FLAG_X:
        return "short-covering" if side == 1 else "long-flush"
    if oi_x < OI_FLAG_X:
        return "oi-flat"
    if funding_pct >= FUNDING_CROWDED_PCT:
        return "crowded-longs" if side == 1 else "trapped-longs"
    if funding_pct <= -FUNDING_CROWDED_PCT:
        return "short-squeeze" if side == 1 else "crowded-shorts"
    return "fresh-longs" if side == 1 else "fresh-shorts"


# ------------------------------ fetching --------------------------------
async def _with_retries(call, semaphore):
    """Returns (result, error_string). Backs off harder on 418/429-style errors."""
    for attempt in range(MAX_RETRIES):
        try:
            async with semaphore:
                return await call(), ""
        except (ccxt.BadSymbol, ccxt.NotSupported) as exc:
            return None, f"{type(exc).__name__}: {exc}"
        except ccxt.DDoSProtection as exc:  # includes RateLimitExceeded
            if attempt == MAX_RETRIES - 1:
                return None, f"{type(exc).__name__}: {exc}"
            await asyncio.sleep(5.0 * (2 ** attempt))
        except Exception as exc:
            if attempt == MAX_RETRIES - 1:
                return None, f"{type(exc).__name__}: {exc}"
            await asyncio.sleep(0.8 * (2 ** attempt))
    return None, "Exceeded retries"


async def fetch_candles(exchange, symbol, since, limit, semaphore):
    return await _with_retries(
        lambda: exchange.fetch_ohlcv(symbol, timeframe=TIMEFRAME, since=since, limit=limit),
        semaphore,
    )


def oi_metrics(amount, open_ts, interval_ms):
    """amount: {timestamp_ms: open interest in contracts}. Returns (OI change % of the signal
    candle, that change as a multiple of the coin's typical per-candle change), or None if the
    needed points are missing."""
    close_ts = open_ts + interval_ms

    def change(t_end):
        a, b = amount.get(t_end - interval_ms), amount.get(t_end)
        return (b / a - 1.0) if (a and b is not None and a > 0) else None

    bar = change(close_ts)
    prior = [abs(c) for j in range(OI_BASELINE_BARS)
             if (c := change(open_ts - j * interval_ms)) is not None]
    if bar is None or len(prior) < OI_MIN_BASELINE:
        return None
    typical = sum(prior) / len(prior)
    if typical <= 0:
        return None
    return bar * 100.0, bar / typical


async def fetch_oi(exchange, symbol, target_open_ms, interval_ms, semaphore):
    """Open-interest metrics for the signal candle (see oi_metrics). Uses contracts (amount),
    not USD value, so a price move alone cannot fake an OI change.
    Returns ((pct, x) or None, error_string)."""
    open_ts = target_open_ms
    since = open_ts - (OI_BASELINE_BARS + 1) * interval_ms
    limit = OI_BASELINE_BARS + 4
    last_error = ""
    for attempt in range(OI_TRIES):
        rows, error = await _with_retries(
            lambda: exchange.fetch_open_interest_history(
                symbol, TIMEFRAME, since, limit, {"endTime": open_ts + 2 * interval_ms}
            ),
            semaphore,
        )
        if error:
            return None, error
        amount = {}
        for r in rows or []:
            try:
                amount[int(r["timestamp"])] = float(r["openInterestAmount"])
            except (KeyError, TypeError, ValueError):
                continue
        result = oi_metrics(amount, open_ts, interval_ms)
        if result is not None:
            return result, ""
        last_error = "OI points for the candle / baseline not available"
        if attempt < OI_TRIES - 1:
            await asyncio.sleep(OI_RETRY_SECONDS)
    return None, last_error


def _interval_hours(value):
    """'8h' / '4h' / 8 -> float hours, else None."""
    try:
        text = str(value).strip().lower()
        return float(text[:-1]) if text.endswith("h") else float(text)
    except (TypeError, ValueError):
        return None


async def fetch_funding(exchange):
    """{symbol: last settled funding rate as % per 8h} for all perpetuals in ONE request.
    Contracts on a 4h/1h funding interval are scaled to an 8h equivalent. Returns {} on failure."""
    try:
        rates = await exchange.fetch_funding_rates()
    except Exception as exc:
        print(f"Warning: could not fetch funding rates ({type(exc).__name__}: {str(exc)[:120]})")
        return {}
    hours_by_id = {}
    try:  # contracts whose funding interval is not the default 8h
        for item in await exchange.fapiPublicGetFundingInfo():
            hours = _interval_hours(item.get("fundingIntervalHours"))
            if hours:
                hours_by_id[item.get("symbol")] = hours
    except Exception:
        pass
    out = {}
    for symbol, r in (rates or {}).items():
        try:
            rate = float(r["fundingRate"])
        except (KeyError, TypeError, ValueError):
            continue
        market_id = (r.get("info") or {}).get("symbol")
        hours = hours_by_id.get(market_id) or _interval_hours(r.get("interval")) or 8.0
        out[symbol] = rate * 100.0 * (8.0 / hours)
    return out


async def server_time_ms(exchange):
    # exchange.milliseconds() is the LOCAL clock; ask the exchange instead.
    try:
        return int(await exchange.fetch_time())
    except Exception:
        return exchange.milliseconds()


async def load_symbols(exchange):
    """Returns (sorted symbols in CONTRACT_GROUPS, {symbol: bucket}, contracts skipped,
    stablecoin-base contracts excluded)."""
    markets = await exchange.load_markets()
    base = [m for m in markets.values()
            if m.get("active") and m.get("swap") and m.get("linear") and m.get("settle") == "USDT"]
    usable = [m for m in base if str(m.get("base", "")).upper() not in EXCLUDE_BASES]
    buckets = {m["symbol"]: bucket_of(m) for m in usable}
    chosen = sorted(sym for sym, b in buckets.items() if group_matches(b, CONTRACT_GROUPS))
    return chosen, buckets, len(base) - len(chosen), len(base) - len(usable)


# ------------------------------- scan -----------------------------------
async def scan_symbol(exchange, symbol, bucket, target_open_ms, interval_ms, semaphore):
    since = target_open_ms - (LOOKBACK_BARS - 1) * interval_ms
    candles, error = await fetch_candles(
        exchange, symbol, since, LOOKBACK_BARS + 3, semaphore
    )
    if error:
        return "error", None, symbol, error

    bars = parse_bars(candles)
    series = contiguous_series(bars, target_open_ms, interval_ms, LOOKBACK_BARS)
    if len(series) < MIN_HISTORY_BARS + 1:
        return "missing", None, symbol, ""  # gap, new listing, or no trades

    f = features(series, BREAK_BARS)
    if f is None:
        return "no_breakout", None, symbol, ""

    later = [b for ts, b in bars.items() if ts > target_open_ms]
    last_price = max(later)[4] if later else None  # forming candle's latest close
    if last_price is None:
        holding = None
    else:
        holding = last_price > f["level"] if f["side"] == 1 else last_price < f["level"]

    price_ok = passes_price_filters(f)
    record = {
        "Symbol": symbol,
        "Bucket": bucket,
        "Direction": "BULLISH" if f["side"] == 1 else "BEARISH",
        "Passed": price_ok,           # updated after the OI step when USE_OI is on
        "Score": 0.0,                 # filled by assign_scores() once OI is known
        "Timeframe": TIMEFRAME,
        "Candle open UTC": fmt_utc(target_open_ms),
        "Candle close UTC": fmt_utc(target_open_ms + interval_ms),
        "Close": f["close"], "Level": f["level"],
        "Last price": last_price, "Holding": holding,
        "Breakout %": f["pct"], "Breakout/ATR": f["atr_mult"],
        "RVOL": f["rvol"], "Close loc": f["close_loc"],
        "Body ratio": f["body_ratio"],
        "OI %": None, "OI x": None, "Funding %/8h": None, "Flag": "",
        "_side": f["side"],
        "_price_ok": price_ok,
    }
    return "candidate", record, symbol, ""


GROUP_SHORT = {"COIN_NON_ALPHA": "COIN", "CRYPTO_INDEX": "INDEX", "PREMARKET": "PRE", "UNKNOWN": "UNK"}
# columns removed first (in this order) when the terminal is too narrow for the table
DROP_ORDER = ("GROUP", "LEVEL", "BODY", "LOC", "FUND%")


def term_width():
    return max(80, shutil.get_terminal_size(fallback=(120, 30)).columns - 1)


def short_symbol(symbol):
    return symbol.split("/")[0]            # 'RPL/USDT:USDT' -> 'RPL'


def note(text):
    print(textwrap.fill(text, width=term_width(), subsequent_indent="  "))


def table_columns(multi_group):
    """(header, alignment, cell formatter) for every column that applies to this run."""
    def oi_pct(r):
        return "n/a" if r["OI x"] is None else f"{r['OI %']:+.2f}"

    def oi_x(r):
        return "n/a" if r["OI x"] is None else f"{r['OI x']:.1f}"

    def fund(r):
        return "n/a" if r["Funding %/8h"] is None else f"{r['Funding %/8h']:+.3f}"

    cols = [
        ("#", ">", lambda i, r: str(i)),
        ("SYMBOL", "<", lambda i, r: short_symbol(r["Symbol"])),
        ("CLOSE", ">", lambda i, r: f"{r['Close']:.6g}"),
        ("LEVEL", ">", lambda i, r: f"{r['Level']:.6g}"),
        ("BRK%", ">", lambda i, r: f"{r['Breakout %']:.2f}"),
        ("xATR", ">", lambda i, r: f"{r['Breakout/ATR']:.1f}"),
        ("RVOL", ">", lambda i, r: f"{r['RVOL']:.1f}"),
        ("LOC", ">", lambda i, r: f"{r['Close loc']:.2f}"),
        ("BODY", ">", lambda i, r: f"{r['Body ratio']:.2f}"),
    ]
    if USE_OI or SHOW_FUNDING_FLAG:
        cols += [("OI%", ">", lambda i, r: oi_pct(r)), ("OIx", ">", lambda i, r: oi_x(r))]
    if SHOW_FUNDING_FLAG:
        cols += [("FUND%", ">", lambda i, r: fund(r)), ("FLAG", "<", lambda i, r: r["Flag"] or "-")]
    cols += [
        ("HOLD", "^", lambda i, r: {True: "yes", False: "NO", None: "?"}[r["Holding"]]),
        ("SCORE", ">", lambda i, r: f"{r['Score']:.1f}"),
    ]
    if multi_group:
        cols.append(("GROUP", "<", lambda i, r: GROUP_SHORT.get(r["Bucket"], r["Bucket"])))
    return cols


def print_top(rows, direction, n_raw, multi_group=False):
    passed = [r for r in rows if r["Passed"]]
    on = [name for name, flag in (("RVOL", USE_RVOL), ("LOC", USE_CLOSE_LOC),
                                  ("SIZE", USE_BREAKOUT_SIZE), ("BODY", USE_BODY_RATIO),
                                  ("OI", USE_OI)) if flag]
    width = term_width()
    shown = passed[:TOP_N]
    print()
    print("=" * width)
    print(f"{direction}: {n_raw} raw -> {len(passed)} passed"
          f"   [filters: {' '.join(on) or 'none'}]" + (f"   top {len(shown)} by score" if shown else ""))
    print("=" * width)
    if not shown:
        print("  Nothing passed the filters")
        return

    cols = table_columns(multi_group)
    cells = [[fn(i, r) for (_, _, fn) in cols] for i, r in enumerate(shown, 1)]

    def widths_of(columns, cell_rows):
        return [max(len(h), *(len(row[j]) for row in cell_rows)) for j, (h, _, _) in enumerate(columns)]

    gap = 2
    widths = widths_of(cols, cells)
    for name in DROP_ORDER:                 # narrow terminal: drop the least important columns
        if sum(widths) + gap * (len(cols) - 1) <= width:
            break
        keep = [j for j, (h, _, _) in enumerate(cols) if h != name]
        if len(keep) == len(cols):
            continue
        cols = [cols[j] for j in keep]
        cells = [[row[j] for j in keep] for row in cells]
        widths = [widths[j] for j in keep]

    def line(values):
        parts = []
        for (h, align, _), w, v in zip(cols, widths, values):
            parts.append(f"{v:{align}{w}}")
        return (" " * gap).join(parts).rstrip()

    print(line([h for h, _, _ in cols]))
    print("-" * min(width, sum(widths) + gap * (len(cols) - 1)))
    for row in cells:
        print(line(row))


# ------------------------------ telegram --------------------------------
def alert_key(row):
    return f"{row['Symbol']}|{row['Direction']}"


def load_alert_state(path):
    """{'SYMBOL|DIRECTION': candle-open ms of the last alert}. Unreadable file -> start fresh."""
    try:
        with path.open(encoding="utf-8") as f:
            return {str(k): int(v) for k, v in json.load(f).items()}
    except FileNotFoundError:
        return {}
    except (OSError, ValueError, TypeError, AttributeError):
        print(f"Warning: {path.name} is unreadable; treating every signal as new.")
        return {}


def save_alert_state(path, state, now_ms):
    state = {k: v for k, v in state.items() if now_ms - v < 7 * 86_400_000}   # forget week-old alerts
    tmp = path.with_suffix(".tmp")
    with tmp.open("w", encoding="utf-8") as f:
        json.dump(state, f)
    tmp.replace(path)


def fresh_signals(rows, state, target_open_ms, interval_ms):
    """Passing rows (already sorted best-first) not alerted within the cooldown window."""
    window = ALERT_COOLDOWN_BARS * interval_ms
    return [r for r in rows if r["Passed"]
            and not (alert_key(r) in state and target_open_ms - state[alert_key(r)] < window)]


def build_alert_chunks(picks, target_open_ms, interval_ms):
    """HTML messages (Telegram limit is 4096 characters each) for {'BULLISH': rows, 'BEARISH': rows}."""
    esc = html.escape
    lines = [f"<b>Breakout scan {TIMEFRAME}</b> | candle closed {fmt_utc(target_open_ms + interval_ms)}"]
    for direction, icon in (("BULLISH", "\U0001F7E2"), ("BEARISH", "\U0001F534")):
        group = picks.get(direction) or []
        if not group:
            continue
        lines += ["", f"{icon} <b>{direction}</b>"]
        for i, r in enumerate(group, 1):
            oi = "n/a" if r["OI x"] is None else f"{r['OI %']:+.2f}% ({r['OI x']:.1f}x)"
            fund = "n/a" if r["Funding %/8h"] is None else f"{r['Funding %/8h']:+.3f}"
            hold = {True: "yes", False: "NO", None: "?"}[r["Holding"]]
            lines.append(
                f"{i}. <b>{esc(short_symbol(r['Symbol']))}</b>  score {r['Score']:.0f} | "
                f"brk {r['Breakout %']:.2f}% ({r['Breakout/ATR']:.1f} ATR) | RVOL {r['RVOL']:.1f} | "
                f"OI {oi} | fund {fund} | {esc(r['Flag'] or '-')} | hold {hold}")
    chunks, current = [], ""
    for line in lines:
        if current and len(current) + len(line) + 1 > 4000:
            chunks.append(current)
            current = ""
        current += ("\n" if current else "") + line
    chunks.append(current)
    return chunks


def telegram_send(text):
    token = TELEGRAM_BOT_TOKEN or os.environ.get("TELEGRAM_BOT_TOKEN", "")
    chat = TELEGRAM_CHAT_ID or os.environ.get("TELEGRAM_CHAT_ID", "")
    data = urlencode({"chat_id": chat, "text": text, "parse_mode": "HTML",
                      "disable_web_page_preview": "true"}).encode()
    with urlopen(Request(f"https://api.telegram.org/bot{token}/sendMessage", data=data), timeout=20) as resp:
        body = json.load(resp)
    if not body.get("ok"):
        raise RuntimeError(body.get("description", "Telegram rejected the message"))


async def send_alerts(bullish, bearish, target_open_ms, interval_ms, folder):
    path = folder / ALERT_STATE_FILE
    state = load_alert_state(path)
    picks = {name: fresh_signals(group, state, target_open_ms, interval_ms)[:TOP_N]
             for name, group in (("BULLISH", bullish), ("BEARISH", bearish))}
    total = sum(len(v) for v in picks.values())
    if not total:
        print("Telegram : no new passing signals")
        return
    chunks = build_alert_chunks(picks, target_open_ms, interval_ms)
    if ALERT_DRY_RUN:
        print(f"Telegram : DRY RUN, {total} new signal(s), nothing sent or remembered")
        for chunk in chunks:
            print(textwrap.indent(html.unescape(re.sub(r"<[^>]+>", "", chunk)), "  | "))
        return
    try:
        for chunk in chunks:
            await asyncio.to_thread(telegram_send, chunk)
    except Exception as exc:        # nothing is remembered, so a re-run of this candle will resend
        print(f"Telegram : alert NOT sent ({type(exc).__name__}: {str(exc)[:120]})")
        return
    for group in picks.values():
        for r in group:
            state[alert_key(r)] = target_open_ms
    save_alert_state(path, state, target_open_ms)
    print(f"Telegram : sent {total} new signal(s)")


def export_csv(path, rows):
    rows = sorted(rows, key=lambda r: (r["Direction"], not r["Passed"], -r["Score"], r["Symbol"]))
    with path.open("w", encoding="utf-8-sig", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=CSV_COLUMNS, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)


def validate_config():
    if TIMEFRAME not in TIMEFRAME_MS:
        raise ValueError(f"Unsupported TIMEFRAME {TIMEFRAME!r}; choose from {list(TIMEFRAME_MS)}")
    if (USE_OI or SHOW_FUNDING_FLAG) and TIMEFRAME not in OI_PERIODS:
        raise ValueError(f"Binance open-interest history has no {TIMEFRAME!r} period; "
                         f"use one of {sorted(OI_PERIODS)} or set USE_OI and SHOW_FUNDING_FLAG to False")
    if (not CONTRACT_GROUPS or isinstance(CONTRACT_GROUPS, str)
            or not {str(x).upper() for x in CONTRACT_GROUPS} <= VALID_GROUPS):
        raise ValueError(f"CONTRACT_GROUPS must be a non-empty tuple/list drawn from {sorted(VALID_GROUPS)}")
    if any(w < 0 for w in SCORE_WEIGHTS.values()):
        raise ValueError("SCORE_WEIGHTS must not be negative")
    if ALERT_COOLDOWN_BARS < 1:
        raise ValueError("ALERT_COOLDOWN_BARS must be at least 1")
    if TELEGRAM_ENABLED and not ALERT_DRY_RUN and not (
            (TELEGRAM_BOT_TOKEN or os.environ.get("TELEGRAM_BOT_TOKEN"))
            and (TELEGRAM_CHAT_ID or os.environ.get("TELEGRAM_CHAT_ID"))):
        raise ValueError("TELEGRAM_ENABLED needs a bot token and chat id "
                         "(TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID settings or environment variables)")
    if not (0 <= MIN_BODY_RATIO <= 1):
        raise ValueError("MIN_BODY_RATIO must be within 0..1")
    if TOP_N < 1 or not (1 <= MAX_CONCURRENT_REQUESTS <= 50) or MAX_RETRIES < 1 or OI_TRIES < 1:
        raise ValueError("TOP_N, MAX_RETRIES and OI_TRIES must be positive; concurrency 1-50")
    if not (1 <= BREAK_BARS < MIN_HISTORY_BARS) or LOOKBACK_BARS + 3 >= 100 \
            or MIN_HISTORY_BARS < max(ATR_BARS + 1, VOL_BARS) or LOOKBACK_BARS < MIN_HISTORY_BARS + 1:
        raise ValueError("Check BREAK_BARS / LOOKBACK_BARS (<97) / MIN_HISTORY_BARS settings")


def make_exchange():
    return ccxt.binance({
        "enableRateLimit": True,
        "timeout": 30_000,
        "options": {"defaultType": "future", "adjustForTimeDifference": True},
    })


async def main():
    validate_config()
    exchange = make_exchange()
    try:
        print("Loading Binance USDT-M perpetuals...")
        symbols, buckets, skipped, excluded = await load_symbols(exchange)
        print("Universe : " + " | ".join(f"{k} {v}" for k, v in sorted(Counter(buckets.values()).items())))
        if not symbols:
            print("No active USDT-M perpetuals found for CONTRACT_GROUPS.")
            return

        interval_ms = TIMEFRAME_MS[TIMEFRAME]
        target_open_ms = last_closed_candle_open(
            await server_time_ms(exchange), interval_ms, CLOSE_GRACE_SECONDS
        )
        picked = Counter(buckets[s] for s in symbols)
        multi_group = len(picked) > 1
        print(f"Scanning : {len(symbols)} contracts [{'+'.join(CONTRACT_GROUPS)}] "
              f"({', '.join(f'{k} {v}' for k, v in sorted(picked.items()))}), {skipped} skipped"
              + (f" incl. {excluded} stablecoin" if excluded else ""))
        print(f"Setup    : {TIMEFRAME} | level = prior {BREAK_BARS} bars | top {TOP_N} per side")
        print(f"Candle   : {fmt_utc(target_open_ms)} -> {fmt_utc(target_open_ms + interval_ms)}")

        semaphore = asyncio.Semaphore(MAX_CONCURRENT_REQUESTS)
        tasks = [scan_symbol(exchange, s, buckets[s], target_open_ms, interval_ms, semaphore) for s in symbols]
        stats = Counter()
        rows, failures = [], []
        for i, task in enumerate(asyncio.as_completed(tasks), 1):
            status, record, symbol, error = await task
            stats[status] += 1
            if record is not None:
                rows.append(record)
            elif status == "error":
                failures.append((symbol, error))
            if i % 150 == 0 or i == len(symbols):
                print(f"Progress : {i}/{len(symbols)}", flush=True)

        oi_missing = 0
        if (USE_OI or SHOW_FUNDING_FLAG) and rows:
            print(f"Open int.: fetching for {len(rows)} raw breakouts...", flush=True)

            async def add_oi(row):
                m, _ = await fetch_oi(exchange, row["Symbol"], target_open_ms,
                                      interval_ms, semaphore)
                if m:
                    row["OI %"], row["OI x"] = m
                return m

            results = await asyncio.gather(*(add_oi(r) for r in rows))
            oi_missing = sum(1 for m in results if m is None)
            if USE_OI:
                for r in rows:
                    r["Passed"] = r["_price_ok"] and passes_oi(r["OI x"])

        if SHOW_FUNDING_FLAG and rows:
            funding = await fetch_funding(exchange)
            for r in rows:
                r["Funding %/8h"] = funding.get(r["Symbol"])
                r["Flag"] = positioning_flag(r["_side"], r["OI x"], r["Funding %/8h"])

        assign_scores(rows)
        bullish = sorted((r for r in rows if r["Direction"] == "BULLISH"),
                         key=lambda r: (not r["Passed"], -r["Score"], r["Symbol"]))
        bearish = sorted((r for r in rows if r["Direction"] == "BEARISH"),
                         key=lambda r: (not r["Passed"], -r["Score"], r["Symbol"]))
        print_top(bullish, "BULLISH", len(bullish), multi_group)
        print_top(bearish, "BEARISH", len(bearish), multi_group)

        folder = Path(__file__).resolve().parent / OUTPUT_DIR
        folder.mkdir(parents=True, exist_ok=True)
        stamp = datetime.fromtimestamp(
            (target_open_ms + interval_ms) / 1000, tz=timezone.utc
        ).strftime("%Y%m%d_%H%M_UTC")
        path = folder / f"simple_breakout_{stamp}.csv"
        export_csv(path, rows)
        if TELEGRAM_ENABLED:
            await send_alerts(bullish, bearish, target_open_ms, interval_ms, folder)

        print()
        print("=" * term_width())
        print(f"Checked {len(symbols)} | raw: {len(bullish)} bullish, {len(bearish)} bearish | "
              f"no breakout {stats['no_breakout']} | short history {stats['missing']} | "
              f"errors {stats['error']}")
        print(f"CSV (all raw breakouts, both sides, with Passed flag and score):\n  {path}")
        note("SCORE: 0-100, average percentile rank of the active factors among today's raw "
             "breakouts on the same side (higher = stronger).")
        note("HOLD: yes = latest price (forming candle) is still beyond the level; "
             "NO = the breakout has already failed.")
        if SHOW_FUNDING_FLAG and rows:
            note("FLAG: what OI + funding suggest about positioning (information only, not a "
                 "filter, not validated). Legend is in the config comments at the top of the file.")
        if (USE_OI or SHOW_FUNDING_FLAG) and oi_missing:
            note(f"Note: OI unavailable for {oi_missing} of {len(rows)} breakouts (shown as n/a "
                 f"and counted as NOT passed). If this is most of them, run the scan a minute "
                 f"or two after the candle closes, or set USE_OI = False.")
        if failures:
            note("Warning: some market requests failed; counts may be incomplete.")
            for symbol, message in failures[:5]:
                print(f"  {symbol}: {message[:160]}")
    finally:
        await exchange.close()


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="replace")
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        print("Interrupted.")
