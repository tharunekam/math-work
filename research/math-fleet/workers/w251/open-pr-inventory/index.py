"""Index actual changed paths of all open upstream PRs for fleet deconfliction."""
import argparse
import datetime as dt
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess

UPSTREAM = "lefttosolve2/open-math-agents"
BASELINE_REVISION = "2e2b268cd66510936e654b2d7e81a4f3a8140c61"
BASELINE_SCRIPT = "research/math-fleet/workers/w68/open-batch-index/audit.py"
FIELDS = """id number title state createdAt updatedAt baseRefName baseRefOid headRefOid
            repository { nameWithOwner } author { login }"""
PATHS = """files(first:8) { totalCount nodes { path changeType } pageInfo { hasNextPage } }"""


def checked_paths(connection):
    """Accept only complete nonempty pages with one unambiguous name per change."""
    if not isinstance(connection, dict):
        return None
    if connection.get("pageInfo", {}).get("hasNextPage") is not False:
        return None
    nodes = connection.get("nodes")
    if (not isinstance(nodes, list) or not nodes or type(connection.get("totalCount")) is not int
            or connection["totalCount"] != len(nodes)):
        return None
    paths = set()
    for item in nodes:
        if not item or item.get("changeType") not in {"ADDED", "DELETED", "MODIFIED"}:
            return None
        path = item.get("path")
        if not isinstance(path, str) or not path or "\0" in path or path in paths:
            return None
        paths.add(path)
    return paths


def discard_cached_empty_paths(db):
    """Recheck inherited zero-file observations in this run's writable cache copy."""
    with db:
        db.execute("""DELETE FROM receipts_v1
                      WHERE EXISTS (SELECT 1 FROM files_v1 AS f
                                    WHERE f.pr=receipts_v1.pr AND f.base=receipts_v1.base
                                      AND f.head=receipts_v1.head AND f.paths='[]')""")
        db.execute("DELETE FROM files_v1 WHERE paths='[]'")


def load_auditor(directory):
    revision = subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
    if revision != BASELINE_REVISION:
        raise ValueError("unexpected immutable path-verifier revision")
    spec = importlib.util.spec_from_file_location("published_path_audit", directory / BASELINE_SCRIPT)
    audit = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(audit)
    return audit


def query_page(audit, cursor, include_paths):
    fields = FIELDS + ("\n" + PATHS if include_paths else "")
    body = """query($cursor:String) {
      repository(owner:"lefttosolve2",name:"open-math-agents") {
        pullRequests(first:100,after:$cursor,states:OPEN,orderBy:{field:CREATED_AT,direction:ASC}) {
          totalCount pageInfo { hasNextPage endCursor } nodes { %s }
        }
      }
      rateLimit { cost remaining resetAt }
    }""" % fields
    result = audit.api_json(["graphql", "--input", "-"], {"query": body, "variables": {"cursor": cursor}},
                            timeout=80)
    conn = ((result.get("data") or {}).get("repository") or {}).get("pullRequests")
    if not conn or not isinstance(conn.get("nodes"), list) or not isinstance(conn.get("totalCount"), int):
        raise audit.ApiFailure(str(result.get("errors", "unavailable PR connection"))[:240])
    if any(not node or any(node.get(k) is None for k in ("id", "number", "baseRefOid", "headRefOid"))
           for node in conn["nodes"]):
        raise audit.ApiFailure("incomplete PR identity in the page")
    for error in result.get("errors", []):
        path = error.get("path", [])
        if len(path) >= 5 and path[:3] == ["repository", "pullRequests", "nodes"] and path[4] == "files":
            index = path[3]
            if type(index) is int and 0 <= index < len(conn["nodes"]):
                conn["nodes"][index]["files"] = None
                continue
        if path and path[0] == "rateLimit":
            continue
        raise audit.ApiFailure(str(error.get("message", "partial membership response"))[:200])
    return conn


def timestamp():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def emit(out, database, rows, cursor, membership_complete, phase, errors, counters):
    cols = ("pr", "base", "head", "changed", "paths", "checked")
    bound = {n: (p["baseRefOid"], p["headRefOid"]) for n, p in rows.items()}
    covered = set()
    with gzip.open(out / "current-paths.jsonl.gz", "wt") as paths:
        for raw in database.execute("SELECT pr,base,head,changed,paths,checked FROM files_v1 ORDER BY pr"):
            rec = dict(zip(cols, raw))
            if bound.get(rec["pr"]) != (rec["base"], rec["head"]):
                continue
            rec["paths"] = json.loads(rec["paths"])
            paths.write(json.dumps(rec, separators=(",", ":")) + "\n")
            covered.add(rec["pr"])
    with gzip.open(out / "current-roster.jsonl.gz", "wt") as f:
        for n in sorted(rows):
            f.write(json.dumps(rows[n], separators=(",", ":")) + "\n")
    with gzip.open(out / "unresolved.jsonl.gz", "wt") as f:
        for n in sorted(set(rows) - covered):
            f.write(json.dumps({"pr": n, "base": bound[n][0], "head": bound[n][1],
                                "reason": errors.get(n, "paths not verified")}) + "\n")
    report = {"upstream": UPSTREAM, "phase": phase, "finished": timestamp(), "head": os.environ["GITHUB_SHA"],
              "run": os.environ["GITHUB_RUN_ID"], "all_base_branches": True,
              "membership_scan_finished": membership_complete, "listed": len(rows), "verified": len(covered),
              "unresolved": len(rows) - len(covered), "cursor": cursor, "counters": counters,
              "status": ("COMPLETE_FOR_LISTED_VERSIONS" if membership_complete and len(covered) == len(rows)
                         else "PARTIAL"),
              "meaning": "Exact paths for each listed immutable base/head pair. Refresh live membership before claiming."}
    report["sha256"] = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(out.glob("*.jsonl.gz"))}
    (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, separators=(",", ":")), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("auditor", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--minutes", type=int, default=145)
    args = parser.parse_args()
    audit = load_auditor(args.auditor)
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    cache = audit.Cache(out / "cache.sqlite")
    discard_cached_empty_paths(cache.db)
    budget = audit.Budget(args.minutes)
    cursor = None
    seen_cursors = set()
    rows, problems = {}, {}
    counters = {"pages": 0, "file_pages": 0, "metadata_fallbacks": 0, "first_reported_total": None,
                "last_reported_total": None}
    membership_complete = False
    resume = out / "summary.json"
    if resume.is_file():
        previous = json.loads(resume.read_text())
        roster = out / "current-roster.jsonl.gz"
        if (previous.get("upstream") != UPSTREAM or not previous.get("all_base_branches")
                or hashlib.sha256(roster.read_bytes()).hexdigest() != previous["sha256"][roster.name]):
            raise ValueError("invalid saved membership")
        with gzip.open(roster, "rt") as data:
            for line in data:
                pr = json.loads(line)
                number, _, _ = audit.version(pr)
                if number in rows:
                    raise ValueError("duplicate saved PR")
                rows[number] = pr
        if len(rows) != previous["listed"]:
            raise ValueError("saved membership count differs")
        cursor = previous["cursor"]
        membership_complete = previous["membership_scan_finished"]
        counters.update(previous["counters"])
        counters["resumed_from_run"] = previous["run"]
        counters.pop("pause", None)
    file_probe_after = counters["pages"]
    try:
        while not membership_complete:
            budget.check()
            if counters["pages"] >= file_probe_after:
                try:
                    conn = query_page(audit, cursor, True)
                    counters["file_pages"] += 1
                except (audit.ApiFailure, subprocess.TimeoutExpired) as error:
                    budget.failure(error)
                    conn = query_page(audit, cursor, False)
                    counters["metadata_fallbacks"] += 1
                    file_probe_after = counters["pages"] + 25
            else:
                conn = query_page(audit, cursor, False)
            counters["pages"] += 1
            counters["last_reported_total"] = conn["totalCount"]
            if counters["first_reported_total"] is None:
                counters["first_reported_total"] = conn["totalCount"]
            page = {}
            for row in conn["nodes"]:
                n, _, _ = audit.version(row)
                if row["state"] != "OPEN" or row["repository"]["nameWithOwner"].lower() != UPSTREAM:
                    raise ValueError("wrong repository or PR state")
                if n in rows or n in page:
                    raise ValueError("duplicate PR in creation-order traversal")
                files = row.pop("files", None)
                page[n] = row
                paths = checked_paths(files)
                if paths is not None:
                    cache.put(dict(row, changedFiles=len(paths)), paths, method="github-file-connection")
            if type(conn["pageInfo"].get("hasNextPage")) is not bool:
                raise ValueError("missing page boundary")
            if not conn["pageInfo"]["hasNextPage"]:
                rows.update(page)
                membership_complete = True
                break
            nxt = conn["pageInfo"]["endCursor"]
            if not nxt or nxt in seen_cursors:
                raise ValueError("invalid membership pagination")
            rows.update(page)
            cursor = nxt
            seen_cursors.add(nxt)
            if counters["pages"] % 25 == 0:
                print("membership pages", counters["pages"], "PRs", len(rows), flush=True)
        emit(out, cache.db, rows, cursor, membership_complete, "roster", problems, counters)
        unresolved = [p for p in rows.values() if cache.get(p) is None]
        # Each bounded repository is discarded after its immutable paths are saved to sqlite.
        for offset in range(0, len(unresolved), 240):
            budget.check()
            subset = {p["number"]: p for p in unresolved[offset:offset+240]}
            scratch = out.parent / "temporary-pr-object-graph.git"
            if scratch.exists():
                raise ValueError("unexpected existing work directory")
            try:
                problems.update(audit.full_history_stage(subset, cache, budget, scratch))
            finally:
                if scratch.exists():
                    shutil.rmtree(scratch)
    except (audit.Paused, audit.oma.Unavailable, subprocess.TimeoutExpired) as error:
        counters["pause"] = str(error)[:260]
    finally:
        emit(out, cache.db, rows, cursor, membership_complete, "final", problems, counters)
        cache.db.close()


if __name__ == "__main__":
    main()
