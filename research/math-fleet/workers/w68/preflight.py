"""Read-only path census of raw Git trees, including opaque and multifile PRs."""
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import sys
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
FIELDS = "oid " + " ".join(
    f'p{i}:file(path:{json.dumps(path)}){{oid}}' for i, path in enumerate(PATHS)
)
FRAGMENT = "... on Commit{" + FIELDS + "}"
RATE = "rateLimit{cost remaining resetAt}"
HEAD = "headRefOid headRef{target{" + FRAGMENT + "}}"
PAGE = 'pageInfo{endCursor hasNextPage}'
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


def absent_candidate_file(error, data):
    """GitHub returns NOT_FOUND alongside null for a missing Commit.file."""
    location = error.get("path") or []
    if not location or error.get("type") != "NOT_FOUND":
        return False
    for index, path in enumerate(PATHS):
        if (location[-1] != f"p{index}" or
                error.get("message") != f"Could not resolve file for path '{path}'."):
            continue
        parent = data
        for key in location[:-1]:
            parent = parent[key]
        return (isinstance(parent, dict) and OID.fullmatch(parent.get("oid", "")) is not None
                and location[-1] in parent and parent[location[-1]] is None)
    return False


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
            unexpected = [error for error in result.get("errors", [])
                          if not absent_candidate_file(error, result.get("data") or {})]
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


def record(stream, label, obj, expected=None):
    oid = require_oid(obj["oid"])
    if expected is not None and oid != require_oid(expected):
        raise ValueError("GitHub returned a different commit OID")
    results = [require_oid(obj[f"p{i}"]["oid"]) if obj[f"p{i}"] is not None else None
               for i in range(len(PATHS))]
    with (OUT / "observations.jsonl").open("a") as handle:
        handle.write(json.dumps([stream, label, oid, results], separators=(",", ":")) + "\n")
    for index, blob in enumerate(results):
        if blob:
            receipt["matches"].append(dict(stream=stream, item=label, commit=oid,
                                           path=PATHS[index], blob=blob))


def fallback(owner, unresolved):
    """Resolve detached/deleted/cross-fork heads against their immutable PR SHA."""
    found = {}
    for offset in range(0, len(unresolved), 25):
        group = unresolved[offset:offset+25]
        body = " ".join(f'a{i}:object(oid:"{require_oid(sha)}"){{{FRAGMENT}}}'
                        for i, (number, sha) in enumerate(group))
        doc = ('query($owner:String!){repository(owner:$owner,name:"'+REPO+'"){'+body+'}'+RATE+'}')
        result = gql(doc, {"owner": owner})
        for i, (num, sha) in enumerate(group):
            obj = result[f"a{i}"]
            if not obj or obj.get("oid") != sha:
                raise ValueError(f"Cannot resolve immutable pull request #{num} head {sha}")
            found[num] = obj
    return found


def control(owner):
    main = query(owner, '$ref:String!', 'ref(qualifiedName:$ref){target{... on Commit{'+FIELDS+
                 ' check:file(path:"tools/check.sh"){oid}}}}', {"ref": "refs/heads/main"})
    obj = main["ref"]["target"]
    receipt["controls"][owner] = {"main":require_oid(obj["oid"]),
                                  "tools/check.sh": require_oid(obj["check"]["oid"])}
    record(owner+"/canonical", "refs/heads/main", obj)
    save()


def scan(owner, kind, cutoff=None):
    stream = f"{owner}/{kind}"
    state = receipt["scans"][stream] = dict(scanned=0, pages=0, cursor=None, complete=False)
    size = 100
    if kind == "refs":
        body = 'refs(refPrefix:"refs/heads/",first:$size,after:$cursor){nodes{name target{'+FRAGMENT+'}} '+PAGE+'}'
        conn = 'refs'
    else:
        merged = kind == "merged"
        state_filter = "MERGED" if merged else "OPEN"
        order = "UPDATED_AT,direction:DESC" if cutoff else "CREATED_AT,direction:ASC"
        body = ('pullRequests(states:'+state_filter+',first:$size,after:$cursor,orderBy:{field:'+order+'})'
                '{nodes{number updatedAt '+('mergedAt mergeCommit{'+FIELDS+'}' if merged else HEAD)+'} '+PAGE+'}')
        conn = 'pullRequests'
    seen_cursors = set()
    while True:
        cursor = state["cursor"]
        result = query(owner, '$size:Int!,$cursor:String', body, {"cursor": cursor, "size": size})
        nodes = result[conn]["nodes"]
        page = result[conn]["pageInfo"]
        due = []
        old = False
        for item in nodes:
            if cutoff and item["updatedAt"] < cutoff:
                old = True
                break
            if kind != "merged" or item["mergedAt"] >= cutoff:
                due.append(item)
        unresolved = []
        if kind.startswith("open"):
            for item in due:
                obj = (item["headRef"] or {}).get("target") or {}
                if obj.get("oid") != require_oid(item["headRefOid"]):
                    unresolved.append((item["number"], item["headRefOid"]))
        resolved = fallback(owner, unresolved)
        for item in due:
            if kind == "refs":
                record(stream, item["name"], item["target"])
            elif kind == "merged":
                if not item["mergeCommit"]:
                    raise ValueError(f"Missing merge commit for PR {item['number']}")
                record(stream, item["number"], item["mergeCommit"])
            else:
                n = item["number"]
                obj = resolved[n] if n in resolved else item["headRef"]["target"]
                record(stream, n, obj, item["headRefOid"])
            state["scanned"] += 1
        state["pages"] += 1
        state["observed_at"] = stamp()
        state["complete"] = old or not page["hasNextPage"]
        if state["complete"]:
            save()
            print(stream, state["scanned"], "checked", flush=True)
            break
        after = page["endCursor"]
        if not after or after in seen_cursors or not nodes:
            raise ValueError("Incomplete or repeating GitHub pagination")
        seen_cursors.add(after)
        state["cursor"] = after
        save()
        if state["pages"] % 20 == 0:
            print(stream, state["scanned"], "checked so far", flush=True)


if __name__ == "__main__":
    try:
        save()
        for owner in (UPSTREAM, FORK):
            control(owner)
        scan(FORK, "refs")
        scan(FORK, "open")
        scan(UPSTREAM, "merged", CUTOFF)
        scan(UPSTREAM, "open")
        for owner in (FORK, UPSTREAM):
            scan(owner, "open_delta", START)
        control(UPSTREAM)
        receipt["complete"] = True
    except Exception as exc:
        receipt["error"] = f"{type(exc).__name__}: {exc}"
        print(receipt["error"], file=sys.stderr)
    finally:
        receipt["finished"] = stamp()
        sha = hashlib.sha256()
        log = OUT / "observations.jsonl"
        if log.exists():
            with log.open("rb") as source:
                for block in iter(lambda: source.read(1024*1024), b""):
                    sha.update(block)
            receipt["observations_sha256"] = sha.hexdigest()
        save()
    sys.exit(0 if receipt["complete"] else 1)
