#!/usr/bin/env python3
"""
Render/cloud wrapper for the Higgsfield promo watcher.

Runs promo_watcher's poll loop in a background thread and serves a small status
page, so it can be deployed as a Render **web service**.

WHY A WEB SERVICE AND NOT A WORKER
    Render's free tier does not include background workers - those are paid. The
    only way to run 24/7 for free is a web service kept awake by an external
    pinger (UptimeRobot etc.), exactly like ASP Exam Checker does.
    `/health` is the endpoint to ping.

ROUTES
    /         human status page (last check, codes found, source health)
    /health   JSON, for UptimeRobot / any watchdog

LOCAL
    python web.py            ->  http://127.0.0.1:8770
"""

from __future__ import annotations

import json
import os
import sys
import threading
import time
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import promo_watcher as pw

STARTED = time.time()
_STATE = {"passes": 0, "last_error": ""}


def _worker():
    """Background poller. Own sqlite connection - they are not thread-safe."""
    cfg = pw.load_config()
    db = pw.db_init()

    if not cfg["telegram"].get("bot_token") or not cfg["telegram"].get("chat_id"):
        print("!! PROMO_TG_TOKEN / PROMO_TG_CHAT are not set - alerts will only "
              "be printed to the log, which nobody is watching. Set them.")

    original = pw.run_once

    def counting_run_once(*a, **kw):
        try:
            result = original(*a, **kw)
            _STATE["passes"] += 1
            _STATE["last_error"] = ""
            return result
        except Exception as exc:                # noqa: BLE001
            _STATE["last_error"] = f"{type(exc).__name__}: {exc}"
            raise

    pw.run_once = counting_run_once
    pw.poll_forever(cfg, db, verbose=True)


def _self_ping():
    """Keep the free instance awake by generating inbound traffic on itself.

    Render spins a free web service down after ~15 min without INBOUND requests.
    A request to our own public URL goes out through Render's edge and comes back
    in, which counts. Same trick ASP Exam Checker uses.

    🔴 IMPORTANT LIMIT: this PREVENTS sleeping, it cannot CURE it. Once the
    instance is actually stopped this thread is stopped too, so nothing pings and
    nothing wakes it. Only an external pinger (UptimeRobot) can recover from
    that, which is why ASP runs both. Keep the external one as the backstop.

    ⚠️ Staying awake 24/7 costs ~744 of the 750 free instance-hours per WORKSPACE
    per month. That is fine here only because this service has a workspace to
    itself - do not add another free service beside it.
    """
    base = os.environ.get("RENDER_EXTERNAL_URL")
    if not base:
        print("no RENDER_EXTERNAL_URL - self-ping disabled (fine locally)")
        return
    url = base.rstrip("/") + "/health"
    interval = int(os.environ.get("PROMO_SELFPING_SECONDS", "600"))
    print(f"self-ping every {interval}s -> {url}")
    while True:
        time.sleep(interval)
        try:
            import urllib.request
            urllib.request.urlopen(url, timeout=30).read()
        except Exception as exc:                # noqa: BLE001 - never kill the thread
            print(f"  ! self-ping failed: {type(exc).__name__}: {exc}")


def _snapshot() -> dict:
    """Read-only status. Own connection, see note in _worker."""
    db = pw.db_init()
    codes = db.execute(
        "SELECT first_seen, confidence, code, credits, source, url "
        "FROM codes ORDER BY first_seen DESC LIMIT 50").fetchall()
    return {
        "ok": True,
        "uptime_seconds": int(time.time() - STARTED),
        "passes": _STATE["passes"],
        "last_error": _STATE["last_error"],
        "last_source_ok": pw.health_get(db, "last_ok", "never"),
        "sources_down_streak": int(pw.health_get(db, "down_streak", "0")),
        # Tracked separately from the total: the slow feeds alone keep
        # sources_down_streak at 0, so a dead X tier used to be invisible here.
        "x_down_streak": int(pw.health_get(db, "x_down_streak", "0")),
        # x-rate-limit-remaining per account, budget is 30 per ~15 min. A 0 here
        # means "budget spent", which is NOT the same as "source down".
        "x_rate_budget": dict(pw._X_BUDGET),
        "x_cooldown_seconds": max(0, int(pw._X_COOLDOWN["until"] - time.time())),
        # Throttled != down. Being parked on a 429 is an expected, self-healing
        # state, so it is reported here and deliberately never alerted.
        "x_throttled": pw.health_get(db, "x_throttled", "0") == "1",
        "x_reader": "graphql" if pw._X_QID_OK.get("UserTweets") else "syndication",
        "x_guest_token_age": (int(time.time() - pw._X_GUEST["minted"])
                              if pw._X_GUEST["minted"] else None),
        "items_seen": pw.seen_count(db),
        "codes_found": len(codes),
        "codes": [
            {"first_seen": r[0], "confidence": r[1], "code": r[2],
             "credits": r[3], "source": r[4], "url": r[5]} for r in codes
        ],
        "now": datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC"),
    }


PAGE = """<!doctype html><meta charset="utf-8">
<title>Higgsfield promo watcher</title>
<style>
 body{{background:#0e0f13;color:#e8e8ea;font:14px/1.6 ui-monospace,Consolas,monospace;
      margin:0;padding:28px}}
 h1{{font-size:17px;margin:0 0 18px;color:#fff}}
 .k{{color:#8b8b94}} .v{{color:#fff}}
 .grid{{display:grid;grid-template-columns:auto 1fr;gap:4px 18px;margin-bottom:24px}}
 .warn{{color:#ffb454}} .bad{{color:#ff5f56}} .good{{color:#4ec9a0}}
 table{{border-collapse:collapse;width:100%;max-width:1000px}}
 td,th{{text-align:left;padding:7px 10px;border-bottom:1px solid #23242b;
        font-size:13px;vertical-align:top}}
 th{{color:#8b8b94;font-weight:400}}
 code{{background:#1c1d24;padding:2px 7px;border-radius:4px;color:#9cdcfe;
       user-select:all}}
 a{{color:#6ba8ff}}
 .empty{{color:#8b8b94;padding:18px 0}}
</style>
<h1>Higgsfield promo watcher</h1>
<div class="grid">
 <span class="k">status</span><span class="{cls}">{status}</span>
 <span class="k">last successful check</span><span class="v">{last_ok}</span>
 <span class="k">passes this boot</span><span class="v">{passes}</span>
 <span class="k">uptime</span><span class="v">{uptime}</span>
 <span class="k">posts seen</span><span class="v">{items}</span>
 <span class="k">codes found</span><span class="v">{ncodes}</span>
</div>
{table}
<p class="k">Redeem: Higgsfield &rarr; avatar (top right) &rarr; Promotion Code. Codes stack.</p>
<p class="k">{now} &middot; <a href="/health">/health</a></p>
"""


def render_page(snap) -> str:
    streak = snap["sources_down_streak"]
    xstreak = snap.get("x_down_streak", 0)
    if streak >= 3:
        status, cls = f"ALL SOURCES DOWN ({streak} passes)", "bad"
    elif streak:
        status, cls = f"sources failing ({streak} passes)", "warn"
    elif snap.get("x_throttled"):
        # Not "down": the reader hit a rate limit and parked on purpose.
        status, cls = "X rate-limited - parked until the window resets", "warn"
    elif xstreak >= 3:
        # The blog keeps the watcher alive, but X is the fast source that
        # actually catches capped drops - so this is a real degradation, not "ok".
        status, cls = f"X TIER DOWN ({xstreak} passes) - slow feeds still polling", "bad"
    elif xstreak:
        status, cls = f"X failing ({xstreak} passes)", "warn"
    else:
        status, cls = "watching", "good"
    if snap.get("x_cooldown_seconds"):
        status += f" - X rate-limit cooldown {snap['x_cooldown_seconds']}s"
    if snap["last_error"]:
        status += f" - {snap['last_error']}"
        cls = "bad"

    if snap["codes"]:
        rows = "".join(
            "<tr><td><code>{c}</code></td><td>{cr}</td><td>{cf}</td>"
            "<td>{s}</td><td>{t}</td><td><a href='{u}'>post</a></td></tr>".format(
                c=c["code"], cr=(c["credits"] or "?"), cf=c["confidence"],
                s=c["source"], t=c["first_seen"], u=c["url"])
            for c in snap["codes"])
        table = ("<table><tr><th>code</th><th>credits</th><th>conf</th>"
                 "<th>source</th><th>first seen</th><th></th></tr>"
                 + rows + "</table>")
    else:
        table = ('<div class="empty">No codes caught yet. '
                 'This is normal - drops are irregular.</div>')

    h, m = divmod(snap["uptime_seconds"] // 60, 60)
    return PAGE.format(
        cls=cls, status=status, last_ok=snap["last_source_ok"],
        passes=snap["passes"], uptime=f"{h}h {m}m", items=snap["items_seen"],
        ncodes=snap["codes_found"], table=table, now=snap["now"])


class Handler(BaseHTTPRequestHandler):
    def _send(self, body: bytes, ctype: str, code: int = 200):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):                            # noqa: N802
        path = self.path.split("?")[0].rstrip("/") or "/"
        try:
            if path == "/health":
                self._send(json.dumps(_snapshot()).encode(), "application/json")
            elif path == "/":
                self._send(render_page(_snapshot()).encode("utf-8"),
                           "text/html; charset=utf-8")
            else:
                self._send(b"not found", "text/plain", 404)
        except Exception as exc:                 # noqa: BLE001
            self._send(json.dumps({"ok": False, "error": str(exc)}).encode(),
                       "application/json", 500)

    def log_message(self, fmt, *args):           # keep the log readable
        return


def main():
    threading.Thread(target=_worker, daemon=True).start()
    threading.Thread(target=_self_ping, daemon=True).start()
    port = int(os.environ.get("PORT", "8770"))
    srv = ThreadingHTTPServer(("0.0.0.0", port), Handler)
    print(f"promo-watcher web on 0.0.0.0:{port}  (ping /health to stay awake)")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\nstopped")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        sys.exit(130)
