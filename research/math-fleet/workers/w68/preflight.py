"""Authenticated, read-only PR metadata and incremental census receipts."""
import datetime as dt
import json
import os
from pathlib import Path
import re
import time
import urllib.error
import urllib.request

UPSTREAM = "lefttosolve2"
FORK = "tharunekam"
REPO = "open-math-agents"
CUTOFF = "2026-12-03T00:00:00Z"
TARGETS = ["Erdos564.erdos_564", "Erdos713.erdos_713.parts.i"]
PATHS = ["proofs/" + target + ".lean" for target in TARGETS]
OID = re.compile(r"^[0-9a-f]{40}$")
OUT = Path("census-receipt")
OUT.mkdir(exist_ok=True)
RATE = "rateLimit{cost remaining resetAt}"
START = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
receipt = dict(started=START, merged_since=CUTOFF, targets=PATHS, complete=False,
               requests=0, scans={}, controls={}, matches=[], run=os.getenv("GITHUB_RUN_ID"),
               source_commit=os.getenv("GITHUB_SHA"))
last_request = 0.0


def stamp():
    return dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def save():
    path = OUT / "summary.tmp"
    path.write_text(json.dumps(receipt, indent=2) + "\n")
    path.replace(OUT / "summary.json")


def gql(query, variables):
    global last_request
    errors = []
    for attempt in range(5):
        delay = max(0, 1.0 - (time.monotonic() - last_request))
        time.sleep(delay)
        last_request = time.monotonic()
        receipt["requests"] += 1
        req = urllib.request.Request(
            "https://api.github.com/graphql", method="POST",
            data=json.dumps({"query": query, "variables": variables}).encode(),
            headers={"Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                     "Content-Type": "application/json", "User-Agent": "math-work-read-only-census"})
        retry_after = 5 * 2 ** attempt
        try:
            with urllib.request.urlopen(req, timeout=60) as response:
                result = json.load(response)
        except urllib.error.HTTPError as exc:
            reason = exc.read(1500).decode(errors="replace")
            errors.append(f"HTTP {exc.code}: {reason}")
            if exc.code not in (403, 429, 500, 502, 503, 504):
                raise RuntimeError(errors[-1]) from exc
            retry_after = max(retry_after, int(exc.headers.get("Retry-After", "0")),
                              60 if exc.code in (403, 429) else 0)
        except (OSError, ValueError) as exc:
            errors.append(str(exc))
        else:
            unexpected = result.get("errors", [])
            if not unexpected:
                data = result["data"]
                rate = data["rateLimit"]
                receipt["last_rate_limit"] = rate
                if rate["remaining"] < 20:
                    reset = dt.datetime.fromisoformat(rate["resetAt"].replace("Z", "+00:00"))
                    time.sleep(max(1, reset.timestamp() - time.time() + 2))
                return data["repository"]
            msg = json.dumps(unexpected)[:2500]
            errors.append(msg)
            if not any(s in msg.lower() for s in ("rate limit", "timeout", "timed", "unavailable", "something went wrong")):
                raise RuntimeError(msg)
            if "rate limit" in msg.lower():
                retry_after = max(60, retry_after)
        if attempt < 4:
            time.sleep(retry_after)
    raise RuntimeError("GitHub returned incomplete data: " + "; ".join(errors)[-3000:])


def query(owner, declarations, body, variables=None):
    doc = ('query($owner:String!,' + declarations + '){repository(owner:$owner,name:"' +
           REPO + '"){' + body + '}' + RATE + '}')
    return gql(doc, {"owner": owner, **(variables or {})})


def require_oid(value):
    if not isinstance(value, str) or not OID.fullmatch(value):
        raise ValueError("Missing or invalid commit/blob OID")
    return value
