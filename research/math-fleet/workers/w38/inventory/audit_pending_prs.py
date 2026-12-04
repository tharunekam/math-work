#!/usr/bin/env python3
"""Read-only cursor audit of public OMA pull requests. No mutations or PR code execution."""
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import time
import urllib.error
import urllib.request

OUT = Path("pending-pr-results")
OUT.mkdir(exist_ok=True)
STARTED = dt.datetime.now(dt.timezone.utc)
DEADLINE = time.monotonic() + 31 * 60
TOKEN = os.environ["GH_TOKEN"]
QUERY = """
query($owner:String!, $name:String!, $after:String, $states:[PullRequestState!],
      $field:PullRequestOrderField!, $direction:OrderDirection!) {
  repository(owner:$owner,name:$name) {
    nameWithOwner
    pullRequests(first:100,after:$after,states:$states,
      orderBy:{field:$field,direction:$direction}) {
      totalCount
      pageInfo {hasNextPage endCursor}
      nodes {
        number title body url state isDraft createdAt updatedAt mergedAt
        headRefName headRefOid baseRefName baseRefOid
        headRepository {nameWithOwner}
        author {login}
      }
    }
  }
  rateLimit {cost remaining resetAt}
}
"""
ID_RE = re.compile(r"(?<![A-Za-z0-9_-])((?:mo|mse|oeis|arxiv|opg|wpc|aist)-[A-Za-z0-9_.-]+|Erdos\d+\.[A-Za-z0-9_.-]+|Rule30\.[A-Za-z0-9_.-]+)")
PROOF_RE = re.compile(r"proofs/([A-Za-z0-9_.-]+)\.lean")
URL_RE = re.compile(r"https?://(?:www\.)?lefttosolve\.com/p/([A-Za-z0-9_.-]+)")
INDEX = {}
PAGES = []
SCANS = []
TOTAL_CALLS = 0

def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()

def write_json(name, obj):
    (OUT / name).write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n")

def query(variables):
    global TOTAL_CALLS
    payload = json.dumps({"query": QUERY, "variables": variables}).encode()
    for attempt in range(5):
        if time.monotonic() > DEADLINE:
            raise RuntimeError("Read-only audit deadline reached; preserved partial inventory.")
        request = urllib.request.Request(
            "https://api.github.com/graphql", data=payload, method="POST",
            headers={"Authorization": "Bearer " + TOKEN, "Accept": "application/vnd.github+json",
                     "Content-Type": "application/json", "User-Agent": "w38-public-pr-inventory"})
        try:
            TOTAL_CALLS += 1
            with urllib.request.urlopen(request, timeout=45) as response:
                raw = response.read()
            obj = json.loads(raw)
            if obj.get("errors"):
                raise RuntimeError("GraphQL query errors: " + json.dumps(obj["errors"])[:1600])
            return obj["data"], hashlib.sha256(raw).hexdigest()
        except urllib.error.HTTPError as exc:
            if exc.code not in (429, 500, 502, 503, 504) or attempt == 4:
                raise RuntimeError("GitHub read-only query HTTP " + str(exc.code)) from exc
            delay = min(30, max(2 ** (attempt + 1), int(exc.headers.get("Retry-After", "0"))))
            print(json.dumps({"event": "read_retry", "http_status": exc.code, "delay_seconds": delay}), flush=True)
            time.sleep(delay)
        except (TimeoutError, urllib.error.URLError) as exc:
            if attempt == 4:
                raise RuntimeError("Read-only query transport retry budget exhausted") from exc
            time.sleep(min(30, 2 ** (attempt + 1)))
    raise RuntimeError("Unreachable retry state")

def add_index(repo, node, mode):
    text = node["title"] + "\n" + (node.get("body") or "")
    kinds = {
        "explicit_proof_path": set(PROOF_RE.findall(text)),
        "problem_url": set(URL_RE.findall(text)),
        "text_mention": set(ID_RE.findall(text)),
    }
    for kind, ids in kinds.items():
        for ident in ids:
            ident = ident.rstrip(".-")
            by_id = INDEX.setdefault(ident, {})
            key = repo + "#" + str(node["number"])
            row = by_id.setdefault(key, {"repository": repo, "number": node["number"],
                "url": node["url"], "state": node["state"], "title": node["title"],
                "head_ref": node["headRefName"], "head_sha": node["headRefOid"],
                "base_ref": node["baseRefName"], "updated_at": node["updatedAt"],
                "modes": [], "evidence": []})
            if kind not in row["evidence"]:
                row["evidence"].append(kind)
            if mode not in row["modes"]:
                row["modes"].append(mode)

def scan(repo, mode, states, field, direction, cutoff=None):
    owner, name = repo.split("/")
    cursor = None
    seen_cursors = set()
    seen_numbers = set()
    page_number = 0
    scan_start = utc()
    with (OUT / (repo.replace("/", "__") + "__" + mode + ".jsonl")).open("w") as sink:
        while True:
            variables = {"owner": owner, "name": name, "after": cursor, "states": states,
                         "field": field, "direction": direction}
            requested = utc()
            data, response_hash = query(variables)
            repository = data.get("repository")
            if not repository:
                raise RuntimeError("Public repository unavailable to read-only audit: " + repo)
            page = repository["pullRequests"]
            nodes = page["nodes"]
            page_number += 1
            sink.write(json.dumps({"repository": repo, "mode": mode, "requested_at": requested,
                "cursor_in": cursor, "response_sha256": response_hash, "page": page,
                "rate_limit": data["rateLimit"]}, separators=(",", ":")) + "\n")
            sink.flush()
            for node in nodes:
                seen_numbers.add(node["number"])
                if cutoff is None or node["updatedAt"] >= cutoff:
                    add_index(repo, node, mode)
            PAGES.append({"repository": repo, "mode": mode, "page": page_number,
                "requested_at": requested, "cursor_in": cursor,
                "cursor_out": page["pageInfo"]["endCursor"], "has_next": page["pageInfo"]["hasNextPage"],
                "nodes": len(nodes), "total_count_at_page": page["totalCount"],
                "response_sha256": response_hash, "rate_limit": data["rateLimit"]})
            if page_number == 1 or page_number % 25 == 0:
                print(json.dumps({"event": "page", "repository": repo, "mode": mode,
                    "page": page_number, "unique_prs": len(seen_numbers),
                    "reported_total": page["totalCount"], "remaining": data["rateLimit"]["remaining"]}), flush=True)
                write_json("PARTIAL_RECEIPT.json", {"started_at": STARTED.isoformat(),
                    "source_commit": os.environ.get("GITHUB_SHA"), "completed_scans": SCANS,
                    "current_repository": repo, "current_mode": mode, "current_page": page_number,
                    "current_unique_prs": len(seen_numbers), "last_page": PAGES[-1]})
            stop_cutoff = cutoff is not None and bool(nodes) and all(n["updatedAt"] < cutoff for n in nodes)
            if not page["pageInfo"]["hasNextPage"] or stop_cutoff:
                SCANS.append({"repository": repo, "mode": mode, "started_at": scan_start,
                    "completed_at": utc(), "pages": page_number, "unique_prs": len(seen_numbers),
                    "last_total_count": page["totalCount"], "termination": "cutoff" if stop_cutoff else "end_cursor",
                    "cutoff": cutoff})
                break
            cursor = page["pageInfo"]["endCursor"]
            if not cursor or cursor in seen_cursors:
                raise RuntimeError("Cursor did not advance")
            seen_cursors.add(cursor)
            if data["rateLimit"]["remaining"] < 5:
                raise RuntimeError("API budget nearly exhausted; partial inventory preserved.")
            time.sleep(0.2)

status = "FAILED"
error = None
try:
    scan("lefttosolve2/open-math-agents", "open", ["OPEN"], "CREATED_AT", "ASC")
    scan("tharunekam/open-math-agents", "open", ["OPEN"], "CREATED_AT", "ASC")
    cutoff = (STARTED - dt.timedelta(hours=24)).isoformat(timespec="seconds").replace("+00:00", "Z")
    scan("lefttosolve2/open-math-agents", "recently_merged", ["MERGED"], "UPDATED_AT", "DESC", cutoff)
    status = "PASS"
except Exception as exc:
    error = type(exc).__name__ + ": " + str(exc)
    print(json.dumps({"event": "audit_failed", "error": error}), flush=True)
finally:
    write_json("PAGES.json", PAGES)
    write_json("PENDING_TARGET_INDEX.json", {k: list(v.values()) for k, v in sorted(INDEX.items())})
    file_hashes = {p.name: {"bytes": p.stat().st_size, "sha256": hashlib.sha256(p.read_bytes()).hexdigest()}
                   for p in sorted(OUT.iterdir()) if p.is_file()}
    write_json("PR_INVENTORY_RECEIPT.json", {"schema_version": 1, "status": status,
        "started_at": STARTED.isoformat(), "finished_at": utc(),
        "source_commit": os.environ.get("GITHUB_SHA"), "query_sha256": hashlib.sha256(QUERY.encode()).hexdigest(),
        "total_http_calls": TOTAL_CALLS, "completed_scans": SCANS, "indexed_targets": len(INDEX),
        "output_files": file_hashes, "error": error,
        "scope": "Read-only cursor traversal, not an atomic snapshot. Every positive candidate still needs a current exact PR/files/claims/live-status recheck. Generic text mentions are distinguished from explicit proof paths; they are conservative exclusions, not proof-status claims."})
if status != "PASS":
    raise SystemExit(1)
