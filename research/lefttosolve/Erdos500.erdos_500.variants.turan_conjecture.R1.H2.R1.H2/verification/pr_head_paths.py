"""Check the exact submitted path in all open PR heads and recent merged heads.

Query each immutable commit's tree entry directly. PR titles and branch names
never participate in matching. Run with a read-only GitHub token in GH_TOKEN.
"""
import argparse
from datetime import datetime, timedelta, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

PROOF = "proofs/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2.lean"
ENTRY = "candidate:file(path:$path){oid path mode}"
COMMIT = "oid " + ENTRY
PAGE = """
query($state:PullRequestState!,$order:IssueOrderField!,$direction:OrderDirection!,
      $cursor:String,$limit:Int!,$path:String!){
 repository(owner:"lefttosolve2",name:"open-math-agents"){
  pullRequests(first:$limit,after:$cursor,states:[$state],orderBy:{field:$order,direction:$direction}){
   pageInfo{endCursor hasNextPage}
   nodes{number state updatedAt mergedAt baseRefName baseRefOid headRefOid
    commits(last:1){nodes{commit{COMMIT_FIELDS}}}
   }
  }
 }
 rateLimit{remaining resetAt cost}
}""".replace("COMMIT_FIELDS", COMMIT)
CONTROL = """
query($head:GitObjectID!,$base:GitObjectID!,$path:String!){
 fork:repository(owner:"tharunekam",name:"open-math-agents"){
   object(oid:$head){... on Commit{COMMIT_FIELDS}}}
 upstream:repository(owner:"lefttosolve2",name:"open-math-agents"){
   object(oid:$base){... on Commit{COMMIT_FIELDS}}}
 rateLimit{remaining resetAt cost}
}""".replace("COMMIT_FIELDS", COMMIT)

FALLBACK = """
query($oid:GitObjectID!,$path:String!){
 repository(owner:"lefttosolve2",name:"open-math-agents"){
   object(oid:$oid){... on Commit{COMMIT_FIELDS}}}
 rateLimit{remaining resetAt cost}
}""".replace("COMMIT_FIELDS", COMMIT)


def utc():
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def response_data(payload, document, variables):
    """Accept only the file resolver's explicit absence for this exact query."""
    data = payload["data"]
    target = variables["path"]
    if target != PROOF:
        raise ValueError("Unexpected registered path")
    for error in payload.get("errors", []):
        at = error.get("path")
        allowed = False
        if (isinstance(at, list) and error.get("type") == "NOT_FOUND" and
                error.get("message") == f"Could not resolve file for path '{target}'."):
            if document == CONTROL:
                allowed = at == ["upstream", "object", "candidate"]
            elif document == FALLBACK:
                allowed = at == ["repository", "object", "candidate"]
            elif document == PAGE and len(at) == 9:
                allowed = (at[:3] == ["repository", "pullRequests", "nodes"] and
                           type(at[3]) is int and at[3] >= 0 and
                           at[4:6] == ["commits", "nodes"] and
                           type(at[6]) is int and at[6] >= 0 and
                           at[7:] == ["commit", "candidate"])
        if not allowed:
            raise RuntimeError(json.dumps(error)[:1800])
        commit = data
        for part in at[:-1]:
            commit = commit[part]
        if (not isinstance(commit, dict) or not isinstance(commit.get("oid"), str)
                or len(commit["oid"]) != 40 or any(c not in "0123456789abcdef" for c in commit["oid"])
                or "candidate" not in commit
                or commit["candidate"] is not None):
            raise ValueError("Absent target is not bound to an explicit candidate:null and commit OID")
        if document == CONTROL and commit["oid"] != variables["base"]:
            raise ValueError("Negative control commit mismatch")
        if document == FALLBACK and commit["oid"] != variables["oid"]:
            raise ValueError("Fallback commit mismatch")
    return data


def query(document, variables):
    body = json.dumps({"query": document, "variables": variables}).encode()
    headers = {"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Content-Type": "application/json",
               "User-Agent": "W390-registered-path-census"}
    request = Request("https://api.github.com/graphql", data=body, headers=headers)
    for attempt in range(5):
        try:
            with urlopen(request, timeout=75) as response:
                payload = json.load(response)
        except HTTPError as error:
            if error.code not in (429, 502, 503, 504) or attempt == 4:
                raise
            time.sleep(max(int(error.headers.get("Retry-After", 0)), 3 * 2**attempt))
            continue
        except (TimeoutError, URLError):
            if attempt == 4:
                raise
            time.sleep(3 * 2**attempt)
            continue
        data = response_data(payload, document, variables)
        rate = data["rateLimit"]
        if rate["remaining"] < 25:
            reset = datetime.fromisoformat(rate["resetAt"].replace("Z", "+00:00")).timestamp()
            time.sleep(max(1, reset - time.time() + 2))
        return data
    raise RuntimeError("GraphQL retry limit")


def check(args):
    dest = args.result
    dest.mkdir(parents=True, exist_ok=True)
    control = query(CONTROL, dict(head=args.head, base=args.base, path=PROOF))
    yes, no = control["fork"]["object"], control["upstream"]["object"]
    if (not yes or yes["oid"] != args.head or not yes["candidate"]
            or yes["candidate"]["oid"] != args.blob or yes["candidate"]["path"] != PROOF
            or not no or no["oid"] != args.base or no["candidate"] is not None):
        raise ValueError("positive fork or negative upstream control failed")
    started = utc()
    recent = (datetime.now(timezone.utc) - timedelta(days=1)).strftime("%Y-%m-%dT%H:%M:%SZ")
    observed, hits, missing, stages = {}, [], [], {}
    for label, state, order, direction, until in (
        ("open", "OPEN", "CREATED_AT", "ASC", None),
        ("merged", "MERGED", "UPDATED_AT", "DESC", recent),
        ("open_updates", "OPEN", "UPDATED_AT", "DESC", started),
    ):
        cursor, pages, visited, limit = None, 0, 0, 100
        while True:
            data = query(PAGE, dict(state=state, order=order, direction=direction, cursor=cursor,
                                    limit=limit, path=PROOF))
            conn = data["repository"]["pullRequests"]
            past = False
            checked_page = []
            for pr in conn["nodes"]:
                if until and pr["updatedAt"] < until:
                    past = True
                    continue
                if state == "MERGED" and (not pr["mergedAt"] or pr["mergedAt"] < recent):
                    continue
                visited += 1
                version = (pr["number"], pr["baseRefOid"], pr["headRefOid"])
                commits = pr["commits"]["nodes"]
                tip = commits[0]["commit"] if len(commits) == 1 else None
                if not tip or tip["oid"] != pr["headRefOid"]:
                    root = query(FALLBACK, dict(oid=pr["headRefOid"], path=PROOF))
                    tip = root["repository"]["object"]
                    if not tip or tip["oid"] != pr["headRefOid"]:
                        missing.append([label, *version])
                        continue
                entry = tip["candidate"]
                if entry is not None and entry["path"] != PROOF:
                    raise ValueError("tree-entry path mismatch")
                row = (pr["number"], pr["baseRefName"], pr["baseRefOid"], tip["oid"],
                       pr["state"], pr["updatedAt"], None if entry is None else entry["oid"])
                if version in observed and observed[version][-1] != row[-1]:
                    raise ValueError("immutable Git tree changed")
                observed[version] = row
                checked_page.append(row)
                if entry is not None:
                    hits.append([label, *row])
            pages += 1
            with gzip.open(dest / "partial-heads.jsonl.gz", "at", encoding="utf-8") as stream:
                for row in checked_page:
                    stream.write(json.dumps(row, separators=(",", ":")) + "\n")
            with (dest / "progress.jsonl").open("a", encoding="utf-8") as stream:
                stream.write(json.dumps({"phase": label, "page": pages, "rows": visited,
                                         "next": conn["pageInfo"], "hit_count": len(hits),
                                         "unresolved": len(missing), "utc": utc()}) + "\n")
            if pages % 50 == 0:
                print(label, pages, visited, "checked", flush=True)
            page = conn["pageInfo"]
            if past or not page["hasNextPage"]:
                break
            if not page["endCursor"] or cursor == page["endCursor"]:
                raise ValueError("invalid cursor")
            cursor = page["endCursor"]
            time.sleep(0.45)
        stages[label] = {"pages": pages, "nodes_in_window": visited, "until": until}
    raw = b"".join((json.dumps(observed[k], separators=(",", ":")) + "\n").encode()
                   for k in sorted(observed))
    (dest / "pr-heads.jsonl.gz").write_bytes(gzip.compress(raw, compresslevel=6, mtime=0))
    report = {"proof_path": PROOF, "started_utc": started, "finished_utc": utc(),
              "positive_control": yes, "negative_control": no, "stages": stages,
              "distinct_versions_inspected": len(observed), "rows_sha256": hashlib.sha256(raw).hexdigest(),
              "hits": hits, "unresolved": missing, "scan_complete": not missing,
              "scope": "Each row binds the registered file's presence or absence to one exact commit. "
                       "Processing open updates after the initial walk catches reopened or updated PRs in the interval. "
                       "A positive entry requires changed-file reconciliation."}
    (dest / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print("W390_EXACT_PATH_REPORT " + json.dumps(report, separators=(",", ":")), flush=True)
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("head")
    p.add_argument("base")
    p.add_argument("blob")
    p.add_argument("result", type=Path)
    report = check(p.parse_args())
    raise SystemExit(0 if report["scan_complete"] else 2)
