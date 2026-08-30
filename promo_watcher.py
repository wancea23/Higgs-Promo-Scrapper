#!/usr/bin/env python3
"""
Higgsfield promo-code watcher.

Watches the official Higgsfield X accounts (via X's own syndication embed
backend) plus the Higgsfield blog and a freebie forum for
CREDIT promo codes as they drop, and pushes them to Telegram immediately.
Built for the capped drops ("100 credits, only first 1,000") where being late
means getting nothing.

USAGE
    python promo_watcher.py --backfill        # first run: learn current feed, DON'T alert
    python promo_watcher.py --once            # single pass
    python promo_watcher.py --loop            # daemon (default 3 min + jitter)
    python promo_watcher.py --test-telegram   # verify the bot token/chat id
    python promo_watcher.py --list            # dump every code found so far

SETUP
    1. edit config.json -> telegram.bot_token + telegram.chat_id
    2. python promo_watcher.py --test-telegram
    3. python promo_watcher.py --backfill      (so you don't get 40 old alerts)
    4. python promo_watcher.py --loop

REDEEM (from the Higgsfield UI)
    avatar, top right -> "Promotion Code" -> paste. Codes STACK, so apply every
    one you catch, consecutively.

VERIFIED 2026-08-29  (X source rewritten - nitter is gone, not down)
    - syndication.twitter.com/srv/timeline-profile/screen-name/<acct>
                                             OK, first-party, no key, no login
    - https://higgsfield.ai/blog/rss.xml     OK, 197 items, posts daily
    - https://onehack.st/c/free-give-away/6.rss  OK, 25 items
    - nitter, ALL instances                  DEAD FOREVER. On 2026-08-24 X Corp
                                             sent cease-and-desist letters
                                             demanding permanent takedown of the
                                             instances and the repo. nitter.net
                                             now answers 410 to every feed and
                                             status.d420.de reports {"hosts":[]}.
                                             Do not go looking for a mirror.
    - reddit search.json                     403 from datacenter IPs; tolerated,
                                             never fatal.

  BEHAVIOUR OF THE NEW X SOURCE - measured per account, 2026-08-29, because it
  is NOT the same for both:
    @higgsfield     20 entries, 8 of them within 3 days = a REAL recent
                    timeline, equivalent to what nitter gave. It even returns
                    both halves of a thread posted 1 second apart, so bursts
                    are not lost on this account.
    @higgsfield_ai  64 entries but only ONE recent: the true newest tweet
                    (which `pageProps.latest_tweet_id` confirms), followed by a
                    stale popularity bag reaching back to 2024. Every
                    `sort_index` equals the request time, so it carries no
                    ordering.
  Hence `x_max_age_days`: the bag reshuffles, so an old tweet can arrive
  "unseen" months later. Old items are recorded but never alert, which is what
  stops a long-dead promo being announced as new.
  SOURCE HEALTH is tracked and alerted on separately for the X tier, because the
  slow feeds alone will otherwise keep the watcher looking healthy while its
  primary, latency-critical source is dead.

REAL CODE FORMATS this was built against (do not "simplify" the regex):
    100_CREDITS_ZLKIG4DX      <- starts with DIGITS
    VEO31STREAMHIGGS_HeCI1    <- mixed-case random suffix
    SORA2MAX_8DOki
    SKETCH2VIDEOHIGGS_xWVAZ
    SORASTREAM_150CREDS
    HIGGSFIELDSORAADS-150     <- hyphen + credit count
    HIGGSFIELDWANUNLIMITED    <- solid caps, no separator
"""

from __future__ import annotations

import argparse
import base64
import html
import json
import os
import random
import re
import sqlite3
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from datetime import datetime, timezone

# Windows consoles here default to cp1250, which cannot encode the emoji used in
# the Telegram alerts - and the "telegram not configured" fallback PRINTS those
# alerts. Without this, a missing bot token turns into a UnicodeEncodeError crash.
for _stream in (sys.stdout, sys.stderr):
    try:
        _stream.reconfigure(encoding="utf-8", errors="replace")
    except (AttributeError, ValueError):
        pass

HERE = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(HERE, "config.json")
DB_PATH = os.path.join(HERE, "promo_seen.db")

BROWSER_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
)
# Reddit requires a descriptive UA and rate-limits generic ones harder.
REDDIT_UA = "windows:higgsfield-promo-watcher:v1.0 (by /u/wancea23)"

# Last seen x-rate-limit-remaining per account. Purely diagnostic - it goes into
# the /health page so a 429 storm is visible as a budget problem rather than
# looking like "X is down again".
_X_BUDGET = {}

# Epoch seconds until which syndication refuses us. The budget is only 30 per
# ~15 min and a 429 costs a request while returning nothing, so once X tells us
# the window is spent we sit out until its own x-rate-limit-reset rather than
# hammering. Shared across accounts: the limit is per-IP, not per-account.
_X_COOLDOWN = {"until": 0.0, "reason": ""}

# Two alternatives, deliberately:
#   1. a core token followed by at least one _ or - group  (100_CREDITS_ZLKIG4DX)
#   2. a solid run of >=11 capitals                        (HIGGSFIELDWANUNLIMITED)
# The 11 is tuned, not arbitrary: Higgsfield SHOUTS in its posts ("ZERO credit
# cost", "7 DAYS"), and the caps words that show up there - UNLIMITED (9),
# REALISTIC (9), EVERYTHING (10), PRODUCTION (10) - are all <= 10. Real solid-caps
# codes are much longer (HIGGSFIELDWANUNLIMITED = 22). Dropping this to 9 floods
# the feed with false positives.
CODE_RE = re.compile(
    r"\b[A-Z0-9]{2,}(?:[_-][A-Za-z0-9]{2,})+\b"
    r"|\b[A-Z]{11,}\b"
)

# How many credits, if the post says so.
CREDITS_RE = re.compile(
    r"(\d{2,5})\s*(?:free\s*)?credits?|credits?\s*[:\-]?\s*(\d{2,5})", re.I
)
CAP_RE = re.compile(r"first\s+([\d,]+)|limited\s+to\s+([\d,]+)|only\s+([\d,]+)", re.I)


# --------------------------------------------------------------------------- #
#  config / db
# --------------------------------------------------------------------------- #
def _env_bool(name, default=None):
    raw = os.environ.get(name)
    if raw is None:
        return default
    return raw.strip().lower() in ("1", "true", "yes", "on")


def load_config() -> dict:
    """config.json, then ENV overrides.

    Env wins so that Render (ephemeral disk, secrets in the dashboard) never
    needs a token committed to git. NEVER put a real token in config.json.
    """
    with open(CONFIG_PATH, encoding="utf-8") as fh:
        cfg = json.load(fh)

    tg = cfg.setdefault("telegram", {})
    tg["bot_token"] = os.environ.get("PROMO_TG_TOKEN") or tg.get("bot_token", "")
    tg["chat_id"] = os.environ.get("PROMO_TG_CHAT") or tg.get("chat_id", "")

    if os.environ.get("PROMO_POLL_SECONDS"):
        cfg["poll_seconds"] = int(os.environ["PROMO_POLL_SECONDS"])
    enable_reddit = _env_bool("PROMO_ENABLE_REDDIT")
    if enable_reddit is not None:
        cfg["enable_reddit"] = enable_reddit
    for key, env in (("nitter_instances", "PROMO_NITTER_INSTANCES"),
                     ("x_accounts", "PROMO_X_ACCOUNTS")):
        if os.environ.get(env):
            cfg[key] = [p.strip() for p in os.environ[env].split(",") if p.strip()]
    return cfg


def db_init() -> sqlite3.Connection:
    db = sqlite3.connect(DB_PATH)
    db.execute(
        "CREATE TABLE IF NOT EXISTS seen_items ("
        " key TEXT PRIMARY KEY, source TEXT, url TEXT, ts TEXT)"
    )
    db.execute(
        "CREATE TABLE IF NOT EXISTS codes ("
        " code TEXT PRIMARY KEY, source TEXT, url TEXT, credits TEXT,"
        " confidence TEXT, first_seen TEXT, text TEXT)"
    )
    db.execute(
        "CREATE TABLE IF NOT EXISTS health ("
        " k TEXT PRIMARY KEY, v TEXT)"
    )
    db.commit()
    return db


def health_get(db, k, default="0"):
    row = db.execute("SELECT v FROM health WHERE k=?", (k,)).fetchone()
    return row[0] if row else default


def health_set(db, k, v):
    db.execute(
        "INSERT INTO health (k,v) VALUES (?,?) "
        "ON CONFLICT(k) DO UPDATE SET v=excluded.v",
        (k, str(v)),
    )
    db.commit()


# --------------------------------------------------------------------------- #
#  http
# --------------------------------------------------------------------------- #
def fetch(url: str, timeout: int = 25) -> bytes:
    req = urllib.request.Request(url, headers={
        "User-Agent": BROWSER_UA,
        "Accept": "application/rss+xml, application/xml, application/json, */*",
        "Accept-Language": "en-US,en;q=0.9",
    })
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def strip_html(s: str) -> str:
    return html.unescape(re.sub(r"<[^>]+>", " ", s or "")).strip()


# --------------------------------------------------------------------------- #
#  sources
# --------------------------------------------------------------------------- #
class XThrottled(RuntimeError):
    """X refused us over BUDGET, not because the source broke.

    Deliberately distinct from every other failure: a 429 cooldown is a
    self-healing condition the watcher CHOSE to sit out, and paging "X TIER DOWN"
    every time it happens is exactly how an alert channel gets muted. run_once()
    keys off this type to leave x_down_streak alone.
    """


# The public web-app bearer. Not a secret and never was - it is a constant inside
# x.com's own JavaScript bundle, identical for every anonymous visitor. It reads
# nothing on its own; it only works once paired with a guest token.
X_WEB_BEARER = ("Bearer AAAAAAAAAAAAAAAAAAAAANRILgAAAAAAnNwIzUejRCOuH5E6I8xn"
                "Zz4puTs%3D1Zv7ttfk8LF81IUq16cHjhLTvJu4FA33AGWWjCpTnA")

_X_GUEST = {"token": "", "minted": 0.0}
_X_UID = {}        # screen_name -> rest_id. A user id never changes; cache forever.
_X_QID_OK = {}     # operation -> the query id that last answered

# X rotates GraphQL query ids without notice and answers a retired one with
# {"message":"Query not found"} rather than anything descriptive, so carry several
# and remember which one worked. All verified against @higgsfield on 2026-08-30.
# If every one 404s, that is the signal to re-read them out of a current x.com
# bundle - it is NOT a sign the account died.
_X_QUERY_IDS = {
    "UserByScreenName": ["sLVLhk0bGj3MVFEKTdax1w", "G3KGOASz96M-Qu0nwmGXNg",
                         "qW5u-DAuXpMEG0zA1F7UGQ"],
    "UserTweets": ["V7H0Ap3_Hh2FyS75OCDO3Q", "HuTx74BxAnezK1gWvYY7zg",
                   "E3opETHurmVJflFsUBVuUQ"],
}


def _x_guest_token(force=False, timeout=20):
    """Mint (and cache) an anonymous guest token.

    THIS IS THE WHOLE REASON THE GRAPHQL PATH BEATS SYNDICATION. The budget here
    is 50 requests per window PER TOKEN, and a fresh token costs one request and
    resets it - so the ceiling is ours to raise.

    Syndication's 30-per-15min is NOT ours to spend. Measured 2026-08-30: a
    first-ever request from a clean home IP came back x-rate-limit-remaining: 0
    on both accounts, with the same reset epoch, and a cookie jar made no
    difference. Since nitter was killed on 24 Aug every ex-nitter scraper
    migrated onto that one endpoint and it is saturated by strangers. Polling
    politely cannot fix a bucket we do not own - which is why demoting it below
    this reader was the only real fix.
    """
    if not force and _X_GUEST["token"] and time.time() - _X_GUEST["minted"] < 7200:
        return _X_GUEST["token"]
    req = urllib.request.Request(
        "https://api.twitter.com/1.1/guest/activate.json", data=b"",
        headers={"Authorization": X_WEB_BEARER, "User-Agent": BROWSER_UA})
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        _X_GUEST["token"] = json.loads(resp.read())["guest_token"]
    _X_GUEST["minted"] = time.time()
    return _X_GUEST["token"]


def _x_gql(op, variables, timeout=25, _fresh=True):
    """One GraphQL read as an anonymous guest.

    Handles the four ways this call rots, because nobody is watching it:
      * 404 "Query not found"         -> query id rotated; try the next one.
      * 400 "features cannot be null" -> X added a required feature flag. It names
        them in the error, so switch those on and retry, instead of pinning a flag
        list that silently goes stale.
      * 401/403                       -> guest token expired; re-mint, retry once.
      * 429                           -> budget spent on THIS token. A fresh token
        is a fresh budget, so re-mint and retry once before declaring a throttle.
    """
    feats, tried = {}, []
    qids = _X_QUERY_IDS[op]
    if _X_QID_OK.get(op):
        qids = [_X_QID_OK[op]] + [q for q in qids if q != _X_QID_OK[op]]

    for qid in qids:
        for _ in range(10):                     # bounded feature negotiation
            url = (f"https://api.twitter.com/graphql/{qid}/{op}"
                   "?variables=" + urllib.parse.quote(json.dumps(variables))
                   + "&features=" + urllib.parse.quote(json.dumps(feats)))
            req = urllib.request.Request(url, headers={
                "Authorization": X_WEB_BEARER,
                "User-Agent": BROWSER_UA,
                "x-guest-token": _x_guest_token(),
                "Accept": "application/json",
            })
            try:
                with urllib.request.urlopen(req, timeout=timeout) as resp:
                    remaining = resp.headers.get("x-rate-limit-remaining")
                    if remaining is not None:
                        try:
                            _X_BUDGET["graphql"] = int(remaining)
                        except ValueError:
                            pass
                    _X_QID_OK[op] = qid
                    return json.loads(resp.read())
            except urllib.error.HTTPError as exc:
                body = exc.read().decode("utf-8", "replace")
                if exc.code == 400:
                    missing = re.search(r"features cannot be null: ([^\"]+)", body)
                    if missing:
                        for f in re.split(r",\s*", missing.group(1)):
                            if f.strip():
                                feats[f.strip()] = True
                        continue
                if exc.code in (401, 403) and _fresh:
                    _x_guest_token(force=True)
                    return _x_gql(op, variables, timeout, _fresh=False)
                if exc.code == 429:
                    _X_BUDGET["graphql"] = 0
                    if _fresh:
                        _x_guest_token(force=True)
                        return _x_gql(op, variables, timeout, _fresh=False)
                    raise XThrottled(
                        "graphql 429 even on a freshly minted guest token")
                tried.append(f"{qid}->{exc.code}")
                break
    raise RuntimeError(f"{op}: every query id failed ({', '.join(tried) or 'none'})")


def _x_user_id(account, timeout=25):
    """rest_id for a screen name. Cached: it costs a request and never changes."""
    if account in _X_UID:
        return _X_UID[account]
    data = _x_gql("UserByScreenName",
                  {"screen_name": account, "withSafetyModeUserFields": True},
                  timeout)
    result = (((data.get("data") or {}).get("user") or {}).get("result") or {})
    uid = result.get("rest_id")
    if not uid:
        raise ValueError(f"no rest_id for @{account} (renamed or suspended?)")
    _X_UID[account] = uid
    return uid


def _x_walk_results(payload):
    """Yield every tweet result object in a UserTweets payload.

    Walks ENTRIES rather than the raw JSON so cursors and promoted slots are
    skipped, and handles both shapes: plain `tweet-<id>` entries, and
    `profile-conversation-*` modules whose tweets hang off `content.items[]`.
    Threads land in those modules - and a thread is exactly where a drop
    announcement continues ("code in the next tweet"), so skipping them is not
    acceptable. Verified: the 2026-08-28 21:22 pair, posted one second apart,
    both come back.
    """
    root = (((payload.get("data") or {}).get("user") or {}).get("result") or {})
    tl = (root.get("timeline_v2") or root.get("timeline") or {}).get("timeline") or {}
    entries = []
    for ins in tl.get("instructions", []) or []:
        entries.extend(ins.get("entries") or [])
        if ins.get("entry"):                    # TimelinePinEntry
            entries.append(ins["entry"])

    for entry in entries:
        content = entry.get("content") or {}
        buckets = []
        if content.get("itemContent"):
            buckets.append(content["itemContent"])
        for sub in content.get("items") or []:
            item = (sub.get("item") or {}).get("itemContent")
            if item:
                buckets.append(item)
        for item in buckets:
            result = (item.get("tweet_results") or {}).get("result")
            if not result:
                continue
            # TweetWithVisibilityResults wraps the real tweet one level deeper.
            yield result.get("tweet", result)


def _x_result_to_item(result, account, max_age_days, now):
    legacy = result.get("legacy") or {}
    tid = result.get("rest_id") or legacy.get("id_str")
    if not tid:
        return None

    # A post over 280 chars keeps its TAIL in note_tweet and leaves full_text
    # truncated. A code sitting past the cut would simply not exist as far as the
    # detector is concerned, so prefer the note text whenever it is present.
    text = legacy.get("full_text") or ""
    note = (((result.get("note_tweet") or {}).get("note_tweet_results") or {})
            .get("result") or {})
    if note.get("text"):
        text = note["text"]

    # Expand t.co links: a code can sit in the display URL and the shortener
    # hides it. Cheap, and it makes the Telegram alert readable too.
    ents = note.get("entity_set") or legacy.get("entities") or {}
    for u in ents.get("urls") or []:
        if u.get("url") and u.get("expanded_url"):
            text = text.replace(u["url"], u["expanded_url"])

    stale = False
    created = legacy.get("created_at") or ""
    if created:
        try:
            when = datetime.strptime(created, "%a %b %d %H:%M:%S %z %Y")
            stale = (now - when).days > max_age_days
        except ValueError:
            pass

    core = ((result.get("core") or {}).get("user_results") or {}).get("result") or {}
    screen = ((core.get("legacy") or {}).get("screen_name")
              or (core.get("core") or {}).get("screen_name") or account)

    return {
        # Same key shape as the syndication reader ON PURPOSE: the two paths must
        # dedupe against each other, or the first failover would re-alert the
        # entire timeline.
        "key": f"x:{account}:{tid}",
        "source": f"X/@{account}",
        "text": strip_html(text),
        "url": f"https://x.com/{screen}/status/{tid}",
        "ts": created,
        "official": True,
        "stale": stale,
    }


def _graphql_items(account, max_age_days, timeout=25):
    """PRIMARY X reader since 2026-08-30: x.com's own GraphQL, read as a guest.

    This is the same data the website itself renders, so it is strictly better
    than the embed backend it replaced: the real timeline (not a popularity bag),
    untruncated text, genuine thread entries - and a budget that can be reset by
    minting a new token rather than one shared with every scraper on the internet.

    Costs 1 request per account per poll, plus one per account per boot to resolve
    the screen name to an id. At the 90s poll that is ~18 per 15 min against a
    per-token 50.
    """
    payload = _x_gql("UserTweets", {
        "userId": _x_user_id(account, timeout),
        "count": 40,
        "includePromotedContent": False,
        "withQuickPromoteEligibilityTweetFields": False,
        "withVoice": False,
        "withV2Timeline": True,
    }, timeout)

    now = datetime.now(timezone.utc)
    items, seen_ids = [], set()
    for result in _x_walk_results(payload):
        item = _x_result_to_item(result, account, max_age_days, now)
        if item and item["key"] not in seen_ids:
            seen_ids.add(item["key"])
            items.append(item)
    if not items:
        # An empty timeline is never legitimate for an account that posts daily:
        # it means the schema moved under us. Fail loudly so the fallback runs.
        raise ValueError(f"UserTweets returned no tweets for @{account}")
    return items


def _syndication_items(account, max_age_days, timeout=25):
    """Read an X timeline from X's OWN embed backend - no API key, no login.

    This replaced nitter on 2026-08-29. Nitter is not "down", it is GONE: on
    24 Aug 2026 X Corp sent cease-and-desist letters demanding permanent takedown
    of the instances AND the repo, nitter.net now answers 410 for every feed, and
    status.d420.de reports {"hosts": []} - zero live instances anywhere. So the
    old `nitter_instances` escape hatch has nothing left to point at.

    WHAT THIS ENDPOINT ACTUALLY GIVES YOU - measured per account, not assumed,
    because the two accounts do NOT behave the same:
      * @higgsfield returned 20 entries, 8 inside 3 days - a genuine recent
        timeline, as good as nitter's, including BOTH tweets of a thread posted
        one second apart. Bursts are not lost here.
      * @higgsfield_ai returned 64 entries but only ONE recent one. The rest is
        a stale popularity bag reaching back to 2024 (nothing at all between
        Nov-2025 and Aug-2026). `pageProps.latest_tweet_id` does confirm that
        single newest tweet, so the fresh end is trustworthy either way.
      * every `sort_index` equals the REQUEST time, so it encodes no ordering.

    Consequence handled here: because the bag reshuffles by popularity, a 2025
    tweet can surface as "unseen" months later. `max_age_days` stops that from
    firing an alert about a long-dead promo - old items are still returned (so
    they get recorded as seen) but carry `stale=True`, and run_once skips those.

    Rate limit is explicit and tight: x-rate-limit-limit: 30 per ~15 min window,
    and Cache-Control: max-age=60 - so polling faster than 60s buys nothing.
    Two accounts at 90s = 20 requests / 15 min, which fits under 30.
    """
    url = ("https://syndication.twitter.com/srv/timeline-profile/screen-name/"
           + urllib.parse.quote(account))
    req = urllib.request.Request(url, headers={
        "User-Agent": BROWSER_UA,
        "Accept": "text/html,application/xhtml+xml",
        "Accept-Language": "en-US,en;q=0.9",
        "Referer": "https://platform.twitter.com/",
    })
    now_t = time.time()
    if now_t < _X_COOLDOWN["until"]:
        raise XThrottled(
            "rate-limit cooldown, %ds left (%s)"
            % (int(_X_COOLDOWN["until"] - now_t), _X_COOLDOWN["reason"]))

    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            body = resp.read().decode("utf-8", "replace")
            remaining = resp.headers.get("x-rate-limit-remaining")
    except urllib.error.HTTPError as exc:
        if exc.code == 429:
            # X hands us the exact reset epoch; trust it rather than guessing a
            # backoff. +5s of slack so we do not wake one tick too early.
            reset = exc.headers.get("x-rate-limit-reset")
            try:
                _X_COOLDOWN["until"] = float(reset) + 5
            except (TypeError, ValueError):
                _X_COOLDOWN["until"] = time.time() + 900
            _X_COOLDOWN["reason"] = f"429 on @{account}"
            _X_BUDGET[account] = 0
            raise XThrottled(
                "syndication 429 on @%s, parked %ds - that budget is shared with "
                "every other ex-nitter scraper, not ours alone"
                % (account, max(0, int(_X_COOLDOWN["until"] - time.time())))
            ) from exc
        raise

    m = re.search(
        r'<script id="__NEXT_DATA__" type="application/json">(.*?)</script>',
        body, re.S)
    if not m:
        raise ValueError("no __NEXT_DATA__ (layout changed or challenge page)")
    props = json.loads(m.group(1))["props"]["pageProps"]

    now = datetime.now(timezone.utc)
    items = []
    for entry in props.get("timeline", {}).get("entries", []):
        tweet = (entry.get("content") or {}).get("tweet")
        if not tweet:
            continue
        tid = tweet.get("id_str") or tweet.get("id")
        if not tid:
            continue
        text = tweet.get("full_text") or tweet.get("text") or ""
        # Expand t.co links: a code can sit in the display URL, and the shortener
        # hides it. Cheap, and it also makes the Telegram alert readable.
        for u in (tweet.get("entities", {}) or {}).get("urls", []) or []:
            if u.get("url") and u.get("expanded_url"):
                text = text.replace(u["url"], u["expanded_url"])
        created = tweet.get("created_at") or ""
        stale = False
        if created:
            try:
                when = datetime.strptime(created, "%a %b %d %H:%M:%S %z %Y")
                stale = (now - when).days > max_age_days
            except ValueError:
                pass
        screen = (tweet.get("user") or {}).get("screen_name") or account
        # `permalink` is a site-relative path ("/higgsfield_ai/status/123"), not a
        # full URL, so it needs the host. Falling back to a hand-built link keeps
        # the alert clickable if that field ever disappears.
        permalink = tweet.get("permalink") or ""
        if permalink.startswith("/"):
            url = "https://x.com" + permalink
        elif permalink.startswith("http"):
            url = permalink
        else:
            url = f"https://x.com/{screen}/status/{tid}"
        items.append({
            "key": f"x:{account}:{tid}",
            "source": f"X/@{account}",
            "text": strip_html(text),
            "url": url,
            "ts": created,
            "official": True,
            "stale": stale,
        })
    if remaining is not None:
        try:
            _X_BUDGET[account] = int(remaining)
        except ValueError:
            pass
    _X_COOLDOWN["until"] = 0.0
    return items


def source_x(account, max_age_days=3, instances=None):
    """X timeline, tried in order of how much of the budget we actually control.

    1. GraphQL as a guest - 50 per window PER TOKEN, and tokens are mintable, so
       a wall here is one we can walk around.
    2. syndication embed  - kept as a fallback, but its 30-per-15min is shared
       with every other ex-nitter scraper and is usually already spent by them.
    3. nitter instances   - dead since the X Corp C&D of 2026-08-24. `instances`
       survives only so a future mirror drops into config without a code change.

    Returns (items, error, throttled). `throttled` means every attempt failed on
    a RATE LIMIT rather than a breakage - the caller uses it to keep an expected,
    self-healing cooldown from firing the "X TIER DOWN" alert.
    """
    errors, throttled = [], True

    for name, reader in (("graphql", _graphql_items),
                         ("syndication", _syndication_items)):
        try:
            return reader(account, max_age_days), None, False
        except XThrottled as exc:
            errors.append(f"{name}: {exc}")
        except Exception as exc:                # noqa: BLE001
            errors.append(f"{name}: {type(exc).__name__}: {exc}")
            throttled = False

    for base in (instances or []):
        url = f"{base.rstrip('/')}/{account}/rss"
        try:
            root = ET.fromstring(fetch(url))    # ParseError => HTML error page
            items = []
            for it in root.findall(".//item"):
                title = strip_html(it.findtext("title") or "")
                desc = strip_html(it.findtext("description") or "")
                link = (it.findtext("link") or "").strip()
                guid = (it.findtext("guid") or link or title)[:300]
                items.append({
                    "key": f"x:{account}:{guid}",
                    "source": f"X/@{account}",
                    "text": title if len(title) >= len(desc) else desc,
                    "url": link or f"https://x.com/{account}",
                    "ts": (it.findtext("pubDate") or "").strip(),
                    "official": True,
                    "stale": False,
                })
            return items, None, False
        except Exception as exc:                # noqa: BLE001
            errors.append(f"{base}: {type(exc).__name__}: {exc}")
            throttled = False
    return [], "; ".join(errors), throttled



def source_rss(name, url, code_only=True, require_terms=None):
    """Generic RSS source, used for first-party and third-party feeds.

    `code_only=True`  - scan new posts for codes but never fire the tier-2
                        "possible promo" alert. Right for Higgsfield's blog: it
                        publishes 2-3 tutorials a day stuffed with the words
                        "credits" and "free", so keyword alerts would be noise,
                        while a real code in a body still gets through.
    `require_terms`   - drop any item not containing one of these. This is what
                        makes a general firehose usable: the OneHack giveaway
                        category is 25 unrelated freebies, of which we only care
                        about the ones naming Higgsfield.
    """
    try:
        root = ET.fromstring(fetch(url))
    except Exception as exc:                    # noqa: BLE001
        return [], f"{type(exc).__name__}: {exc}"
    items = []
    for it in root.findall(".//item"):
        title = strip_html(it.findtext("title") or "")
        desc = strip_html(it.findtext("description") or "")
        link = (it.findtext("link") or "").strip()
        text = (title + " - " + desc).strip(" -")
        if require_terms and not any(t.lower() in text.lower() for t in require_terms):
            continue
        items.append({
            "key": f"rss:{name}:{(it.findtext('guid') or link or title)[:300]}",
            "source": name,
            "text": text,
            "url": link,
            "ts": (it.findtext("pubDate") or "").strip(),
            "official": True,
            "code_only": code_only,
        })
    return items, None


_REDDIT_TOKEN = {"value": None, "expires": 0}


def reddit_token(cfg):
    """App-only OAuth token, cached until ~1 min before expiry.

    WHY THIS EXISTS: plain www.reddit.com/search.json returns 403 to datacenter
    IPs (confirmed from two of them), and Render is a datacenter IP. OAuth is the
    supported way in and lifts the block entirely - free, 100 req/min.

    Register at reddit.com/prefs/apps -> "script" (or "installed app"), then set
    PROMO_REDDIT_ID / PROMO_REDDIT_SECRET. An installed app has no secret; leave
    it empty and the installed_client grant is used instead.
    """
    now = time.time()
    if _REDDIT_TOKEN["value"] and now < _REDDIT_TOKEN["expires"]:
        return _REDDIT_TOKEN["value"]

    cid = os.environ.get("PROMO_REDDIT_ID") or cfg.get("reddit_client_id") or ""
    secret = os.environ.get("PROMO_REDDIT_SECRET") or cfg.get("reddit_client_secret") or ""
    if not cid:
        return None

    if secret:
        body = {"grant_type": "client_credentials"}
    else:
        body = {"grant_type": "https://oauth.reddit.com/grants/installed_client",
                "device_id": "DO_NOT_TRACK_THIS_DEVICE"}

    basic = base64.b64encode(f"{cid}:{secret}".encode()).decode()
    req = urllib.request.Request(
        "https://www.reddit.com/api/v1/access_token",
        data=urllib.parse.urlencode(body).encode(),
        headers={"Authorization": f"Basic {basic}",
                 "User-Agent": REDDIT_UA,
                 "Content-Type": "application/x-www-form-urlencoded"},
    )
    try:
        data = json.loads(urllib.request.urlopen(req, timeout=25).read())
    except Exception as exc:                    # noqa: BLE001
        print(f"  ! reddit auth failed: {type(exc).__name__}: {exc}")
        return None
    tok = data.get("access_token")
    if tok:
        _REDDIT_TOKEN["value"] = tok
        _REDDIT_TOKEN["expires"] = now + int(data.get("expires_in", 3600)) - 60
    return tok


def source_reddit_search(query, cfg):
    token = reddit_token(cfg)
    qs = urllib.parse.quote(query)
    if token:
        url = f"https://oauth.reddit.com/search?q={qs}&sort=new&t=week&limit=50"
        req = urllib.request.Request(url, headers={
            "Authorization": f"bearer {token}", "User-Agent": REDDIT_UA})
    else:
        # No credentials: fall back to the public endpoint. Works from a home IP,
        # 403s from a datacenter.
        url = f"https://www.reddit.com/search.json?q={qs}&sort=new&t=week&limit=50"
        req = urllib.request.Request(url, headers={"User-Agent": BROWSER_UA})
    try:
        data = json.loads(urllib.request.urlopen(req, timeout=25).read())
    except Exception as exc:                    # noqa: BLE001
        return [], f"{type(exc).__name__}: {exc}"
    items = []
    for child in data.get("data", {}).get("children", []):
        d = child.get("data", {})
        body = " ".join(filter(None, [d.get("title"), d.get("selftext")]))
        items.append({
            "key": "reddit:" + str(d.get("id")),
            "source": "reddit/r/" + str(d.get("subreddit")),
            "text": strip_html(body),
            "url": "https://www.reddit.com" + str(d.get("permalink", "")),
            "ts": datetime.fromtimestamp(
                d.get("created_utc", 0), timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
            "official": False,
        })
    return items, None


# --------------------------------------------------------------------------- #
#  detection
# --------------------------------------------------------------------------- #
def extract_codes(text: str, stoplist_lc: set) -> list:
    """Return [(code, confidence)] - high recall on purpose."""
    out = []
    for raw in CODE_RE.findall(text or ""):
        code = raw.strip("-_")
        if len(code) < 6 or code.lower() in stoplist_lc:
            continue
        # a token made only of stop-words joined by separators is noise
        # ("AI-POWERED", "SEEDANCE-2")
        parts = [p for p in re.split(r"[_-]", code) if p]
        if parts and all(p.lower() in stoplist_lc for p in parts):
            continue
        # Reject hyphenated ENGLISH compounds. Two live runs produced two waves:
        #   all-lowercase parts  -> "30-second", "AI-native", "95-minute"
        #   Title-Case parts     -> "30-Day", "AI-Tools", "26-Shot"
        # So the rule is casing-agnostic: a part that is a letter followed only by
        # lowercase letters is a WORD, not a code fragment. Every real code part
        # survives this because none of them look like a word - they either start
        # with a digit (100, 150CREDS, 8DOki) or carry interior capitals
        # (HeCI1, xWVAZ, ZLKIG4DX, CREDITS, SORASTREAM).
        # If a code ever does ship a word-shaped suffix, the post itself still
        # reaches you: it will say "promo"/"credits" and fire the tier-2 alert.
        if any(re.fullmatch(r"[A-Za-z][a-z]+", p) for p in parts):
            continue

        has_sep = ("_" in code) or ("-" in code)
        has_digit = any(ch.isdigit() for ch in code)
        conf = "HIGH" if (has_sep and has_digit) else ("HIGH" if has_sep else "MED")
        out.append((code, conf))
    # de-dup, keep best confidence, preserve order
    best = {}
    for code, conf in out:
        if code not in best or (conf == "HIGH" and best[code] == "MED"):
            best[code] = conf
    return list(best.items())


def find_credits(text: str):
    m = CREDITS_RE.search(text or "")
    if not m:
        return None
    return next((g for g in m.groups() if g), None)


def find_cap(text: str):
    m = CAP_RE.search(text or "")
    if not m:
        return None
    return next((g for g in m.groups() if g), None)


def has_keyword(text: str, keywords) -> bool:
    low = (text or "").lower()
    return any(k.lower() in low for k in keywords)


# --------------------------------------------------------------------------- #
#  telegram
# --------------------------------------------------------------------------- #
def send_telegram(cfg, text: str) -> bool:
    tg = cfg.get("telegram", {})
    if not tg.get("bot_token") or not tg.get("chat_id"):
        print("  ! telegram not configured - printing instead")
        print(re.sub(r"<[^>]+>", "", text))
        return False
    payload = json.dumps({
        "chat_id": tg["chat_id"],
        "text": text,
        "parse_mode": "HTML",
        "disable_web_page_preview": True,
    }).encode()
    req = urllib.request.Request(
        f"https://api.telegram.org/bot{tg['bot_token']}/sendMessage",
        data=payload, headers={"Content-Type": "application/json"},
    )
    try:
        urllib.request.urlopen(req, timeout=20).read()
        return True
    except Exception as exc:                    # noqa: BLE001
        print(f"  ! telegram failed: {type(exc).__name__}: {exc}")
        return False


def esc(s: str) -> str:
    return (s or "").replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def code_alert(code, conf, credits, cap, item) -> str:
    head = "\U0001F6A8 <b>HIGGSFIELD CODE</b>"
    if credits:
        head += f" - {esc(credits)} credits"
    if cap:
        head += f" (first {esc(cap)}!)"
    lines = [
        head,
        "",
        f"<code>{esc(code)}</code>",
        "",
        f"confidence: {conf} | {esc(item['source'])} | {esc(item.get('ts',''))}",
        esc((item.get("text") or "")[:400]),
        "",
        f'<a href="{esc(item.get("url",""))}">source post</a>',
        "Redeem: avatar (top right) -> Promotion Code. Codes STACK.",
    ]
    return "\n".join(lines)


def watch_alert(item) -> str:
    return "\n".join([
        "\U0001F440 <b>possible Higgsfield promo</b> (no code token found)",
        "",
        f"{esc(item['source'])} | {esc(item.get('ts',''))}",
        esc((item.get("text") or "")[:600]),
        "",
        f'<a href="{esc(item.get("url",""))}">open</a>',
    ])


# --------------------------------------------------------------------------- #
#  one pass
# --------------------------------------------------------------------------- #
_LAST_POLL = {}


def _due(key, interval):
    """Per-source rate limiting.

    The X accounts are the only source that needs to be fast: codes are capped by
    CLAIM COUNT ("first 1,000"), so latency after the post is what decides whether
    you get anything. The blog publishes 2-3 times a day and the forums even less,
    so polling those on the same short interval would just be load - and nitter.net
    is a single free volunteer mirror that we do not want to get throttled by.
    """
    now = time.time()
    if now - _LAST_POLL.get(key, 0) < interval:
        return False
    _LAST_POLL[key] = now
    return True


def collect(cfg):
    """Gather items from due sources.

    Returns (items, errors, ok, attempted, fast_ok, fast_attempted,
    fast_throttled). The fast counts cover only the X accounts, which are polled
    every tick; the slow feeds are `_due()`-gated and are simply absent from most
    ticks. Reporting them separately is what lets run_once() say "the X tier is
    down" instead of the false "ALL SOURCES DOWN" it used to send while the blog
    was healthy - and `fast_throttled` splits that once more, so a 429 cooldown
    (expected, self-healing) does not read as an outage either.
    """
    items, errors, ok, attempted = [], [], 0, 0
    fast_throttled = 0
    # No default any more: nitter is gone (X Corp C&D, 2026-08-24) and there is
    # no mirror to fall back to. Empty list = syndication only.
    instances = cfg.get("nitter_instances") or []
    slow = int(cfg.get("slow_source_seconds", 900))
    max_age = int(cfg.get("x_max_age_days", 3))
    fast_ok = fast_attempted = 0

    for account in cfg.get("x_accounts", []):
        attempted += 1
        fast_attempted += 1
        got, err, throttled = source_x(account, max_age, instances)
        if err and not got:
            errors.append(f"X/@{account}: {err}")
            if throttled:
                fast_throttled += 1
        else:
            ok += 1
            fast_ok += 1
            items.extend(got)

    for feed in cfg.get("rss_feeds", []):
        name = feed.get("name", "rss")
        if not _due(f"rss:{name}", int(feed.get("interval_seconds", slow))):
            continue
        attempted += 1
        got, err = source_rss(name, feed["url"], feed.get("code_only", True),
                              feed.get("require_terms"))
        if err and not got:
            errors.append(f"{name}: {err}")
        else:
            ok += 1
            items.extend(got)

    if cfg.get("enable_reddit", True):
        for query in cfg.get("reddit_queries", []):
            if not _due(f"reddit:{query}", slow):
                continue
            attempted += 1
            got, err = source_reddit_search(query, cfg)
            if err and not got:
                errors.append(f"reddit '{query}': {err}")
            else:
                ok += 1
                items.extend(got)
            time.sleep(2)                       # be polite

    return items, errors, ok, attempted, fast_ok, fast_attempted, fast_throttled


def run_once(cfg, db, backfill=False, verbose=True):
    stoplist_lc = {s.lower() for s in cfg.get("stoplist", [])}
    keywords = cfg.get("keywords", [])
    now = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")

    (items, errors, ok_sources, attempted, fast_ok, fast_attempted,
     fast_throttled) = collect(cfg)
    if verbose:
        print(f"[{now}] sources ok={ok_sources}/{attempted} "
              f"failed={len(errors)} items={len(items)}")
        for e in errors:
            print(f"  ! {e}")

    # ---- source health: never fail silently -------------------------------- #
    # Two DIFFERENT failures, reported differently on purpose. The old code had a
    # single counter and a single message, so a dead X tier alerted "ALL SOURCES
    # DOWN" while the blog feed was perfectly healthy - which is exactly the state
    # nitter's takedown produced (down_streak 8 with last_ok only 14 min old). An
    # alert that overstates the damage is an alert you learn to ignore.
    #
    # Both counters are also gated on something actually having been ATTEMPTED:
    # with per-source intervals, a tick that skipped a feed must not read as that
    # feed failing.
    limit = int(cfg.get("alert_on_sources_down", 3))
    slow_attempted = attempted - fast_attempted
    slow_ok = ok_sources - fast_ok

    # "ALL SOURCES DOWN" must mean ALL OF THEM, so it requires that a SLOW feed
    # was actually attempted this pass and also failed. Without that guard the
    # X accounts alone decide it: they are polled every tick while the slow feeds
    # are 900s-gated, so on most ticks `attempted` IS just the two X accounts and
    # a dead X tier reads as the whole watcher being down. That is the false
    # alarm this change exists to kill - it was still firing after the first
    # attempt at the fix, which is why the counters are split explicitly here.
    if ok_sources == 0 and slow_attempted > 0:
        streak = int(health_get(db, "down_streak", "0")) + 1
        health_set(db, "down_streak", streak)
        if streak == limit and not backfill:
            send_telegram(cfg, "⚠️ <b>promo-watcher: ALL SOURCES DOWN</b>\n\n"
                               + esc("\n".join(errors)[:900])
                               + "\n\nEvery attempted source failed - that is the whole "
                                 "watcher, not one feed. Check the service is reachable.")
        return 0
    if slow_ok > 0:
        # Only a slow feed answering proves the watcher as a whole is alive.
        health_set(db, "down_streak", 0)
    if ok_sources > 0:
        health_set(db, "last_ok", now)

    # The X tier alone being dead is the case that used to hide: the slow feeds
    # keep the watcher reading "ok" while its PRIMARY, latency-critical source is
    # gone. That is precisely what nitter's takedown did, and nothing said so.
    # A RATE LIMIT IS NOT AN OUTAGE. When every X account failed purely because
    # we are parked on a 429, the source is fine, the watcher decided to wait,
    # and it will recover by itself - so the streak is left exactly where it was:
    # not advanced (this is not evidence of breakage) and not reset (nothing was
    # actually read). Sending "X TIER DOWN" for this is what trained the user to
    # ignore the channel; the state is visible in /health instead.
    if fast_attempted and fast_ok == 0 and fast_throttled == fast_attempted:
        health_set(db, "x_throttled", "1")
    elif fast_attempted and fast_ok == 0:
        health_set(db, "x_throttled", "0")
        fstreak = int(health_get(db, "x_down_streak", "0")) + 1
        health_set(db, "x_down_streak", fstreak)
        if fstreak == limit and not backfill:
            send_telegram(cfg, "⚠️ <b>promo-watcher: X TIER DOWN</b>\n\n"
                               + esc("\n".join(e for e in errors
                                                if e.startswith("X/"))[:900])
                               + "\n\nThe blog and forum feeds are still being polled, but "
                                 "the X accounts are the fast source that catches capped "
                                 "drops. This is NOT a rate limit - those are reported as "
                                 "throttled in /health and never alert. X is read via "
                                 "x.com GraphQL as a guest, with the syndication embed as "
                                 "fallback; both failing for non-budget reasons usually "
                                 "means the GraphQL query ids were rotated and need "
                                 "re-reading from a current x.com bundle.")
    else:
        health_set(db, "x_down_streak", 0)
        health_set(db, "x_throttled", "0")

    new_codes = 0
    for item in items:
        seen = db.execute("SELECT 1 FROM seen_items WHERE key=?",
                          (item["key"],)).fetchone()
        if seen:
            continue
        db.execute("INSERT OR IGNORE INTO seen_items (key,source,url,ts) VALUES (?,?,?,?)",
                   (item["key"], item["source"], item.get("url", ""), now))

        # X's syndication timeline mixes the genuine newest tweet with a bag of
        # OLD popular ones, and that bag reshuffles. A 2025 tweet can therefore
        # arrive "unseen" today. It is recorded above (so it never arrives twice)
        # but it must not alert: announcing a promo that closed months ago is the
        # fastest way to make these notifications worthless.
        if item.get("stale"):
            continue

        text = item.get("text") or ""
        kw = has_keyword(text, keywords)
        # Official accounts: always scan for codes. Third-party: only if the
        # post also talks about promos, or the noise is unmanageable.
        codes = extract_codes(text, stoplist_lc) if (item["official"] or kw) else []

        credits = find_credits(text)
        cap = find_cap(text)

        for code, conf in codes:
            already = db.execute("SELECT 1 FROM codes WHERE code=?", (code,)).fetchone()
            if already:
                continue
            db.execute(
                "INSERT OR IGNORE INTO codes "
                "(code,source,url,credits,confidence,first_seen,text) "
                "VALUES (?,?,?,?,?,?,?)",
                (code, item["source"], item.get("url", ""), credits or "",
                 conf, now, text[:1000]),
            )
            new_codes += 1
            if verbose:
                print(f"  + CODE [{conf}] {code}"
                      + (f" ({credits} credits)" if credits else ""))
            if not backfill:
                send_telegram(cfg, code_alert(code, conf, credits, cap, item))

        # keyword hit but nothing code-shaped -> low-priority heads-up
        if (not codes and kw and not backfill and not item.get("code_only")
                and cfg.get("alert_keyword_only", True)):
            if verbose:
                print(f"  ~ watch: {text[:90]}")
            send_telegram(cfg, watch_alert(item))

    db.commit()
    if verbose:
        print(f"  -> {new_codes} new code(s)"
              + (" (backfill: no alerts sent)" if backfill else ""))
    return new_codes


def find_chat_id(cfg) -> None:
    """Print the chat id(s) that have talked to the bot.

    Telegram never reveals a chat id until that chat messages the bot first, so
    this is always: open t.me/<bot>, press START, then run this.
    """
    token = cfg.get("telegram", {}).get("bot_token")
    if not token:
        print("no bot token (set PROMO_TG_TOKEN or config.json)")
        return
    try:
        raw = fetch(f"https://api.telegram.org/bot{token}/getUpdates")
        data = json.loads(raw)
    except Exception as exc:                    # noqa: BLE001
        print(f"getUpdates failed: {type(exc).__name__}: {exc}")
        return

    found = {}
    for upd in data.get("result", []):
        for key in ("message", "my_chat_member", "channel_post", "edited_message"):
            chat = (upd.get(key) or {}).get("chat") or {}
            if chat.get("id"):
                found[chat["id"]] = (chat.get("type"),
                                     chat.get("username") or chat.get("first_name"))
    if not found:
        print("No chats yet. Open the bot in Telegram, press START, then re-run.")
        return
    for cid, (ctype, name) in found.items():
        print(f"  chat_id = {cid}   ({ctype}, {name})")
    print("\nSet this as PROMO_TG_CHAT on Render (or telegram.chat_id locally).")


def seen_count(db) -> int:
    return db.execute("SELECT COUNT(*) FROM seen_items").fetchone()[0]


def poll_forever(cfg, db, verbose=True, stop_flag=None):
    """The shared loop used by both --loop and web.py.

    🔴 Render's free disk is EPHEMERAL: every redeploy/restart wipes promo_seen.db.
    Without this guard the first pass after each restart would re-alert all ~40
    posts currently in the feeds. So an empty DB always gets a silent backfill.
    """
    if seen_count(db) == 0:
        if verbose:
            print("fresh DB -> silent backfill first (no alert flood)")
        run_once(cfg, db, backfill=True, verbose=verbose)

    base = int(cfg.get("poll_seconds", 180))
    jitter = int(cfg.get("jitter_seconds", 30))
    while not (stop_flag and stop_flag()):
        try:
            run_once(cfg, db, verbose=verbose)
        except Exception as exc:                # noqa: BLE001 - never die
            print(f"  !! pass failed: {type(exc).__name__}: {exc}")
        time.sleep(base + random.randint(0, jitter))


# --------------------------------------------------------------------------- #
#  cli
# --------------------------------------------------------------------------- #
def cmd_list(db):
    rows = db.execute(
        "SELECT first_seen, confidence, code, credits, source, url "
        "FROM codes ORDER BY first_seen DESC").fetchall()
    if not rows:
        print("no codes recorded yet")
        return
    print(f"{len(rows)} code(s), newest first:\n")
    for ts, conf, code, credits, source, url in rows:
        extra = f" {credits}cr" if credits else ""
        print(f"  [{conf:4}] {code:<32}{extra:<8} {ts}  {source}")
        print(f"           {url}")


def main():
    ap = argparse.ArgumentParser(description="Higgsfield promo-code watcher")
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--once", action="store_true", help="one pass, then exit")
    g.add_argument("--loop", action="store_true", help="poll forever")
    g.add_argument("--backfill", action="store_true",
                   help="learn the current feeds WITHOUT alerting (run this first)")
    g.add_argument("--test-telegram", action="store_true")
    g.add_argument("--find-chat", action="store_true",
                   help="print the chat id after you press START on the bot")
    g.add_argument("--list", action="store_true", help="dump codes found so far")
    args = ap.parse_args()

    cfg = load_config()

    if args.find_chat:
        find_chat_id(cfg)
        return

    db = db_init()

    if args.test_telegram:
        ok = send_telegram(cfg, "✅ <b>promo-watcher</b> is wired up correctly.")
        print("telegram OK" if ok else "telegram NOT configured / failed")
        return

    if args.list:
        cmd_list(db)
        return

    if args.backfill:
        run_once(cfg, db, backfill=True)
        print("\nBackfill done. Existing posts are now marked as seen.")
        print("Next: python promo_watcher.py --loop")
        return

    if args.once:
        run_once(cfg, db)
        return

    print(f"watching every ~{cfg.get('poll_seconds', 180)}s (Ctrl+C to stop)")
    try:
        poll_forever(cfg, db)
    except KeyboardInterrupt:
        print("\nstopped")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        sys.exit(130)
