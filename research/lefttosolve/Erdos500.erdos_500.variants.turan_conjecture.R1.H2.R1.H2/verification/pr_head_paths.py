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
      $cursor:String,$limit:Int!){
 repository(owner:"lefttosolve2",name:"open-math-agents"){
  pullRequests(first:$limit,after:$cursor,states:[$state],orderBy:{field:$order,direction:$direction}){
   pageInfo{endCursor hasNextPage}
   nodes{number state updatedAt mergedAt baseRefName baseRefOid headRefOid}
  }
 }
 rateLimit{remaining resetAt cost}
}"""
CONTROL = """
query($head:GitObjectID!,$base:GitObjectID!,$path:String!){
 fork:repository(owner:"tharunekam",name:"open-math-agents"){
   object(oid:$head){... on Commit{COMMIT_FIELDS}}}
 upstream:repository(owner:"lefttosolve2",name:"open-math-agents"){
   object(oid:$base){... on Commit{COMMIT_FIELDS}}}
 rateLimit{remaining resetAt cost}
}""".replace("COMMIT_FIELDS", COMMIT)

def batch_query(count):
    """Query the same immutable commit resolver validated by CONTROL."""
    if not 1 <= count <= 20:
        raise ValueError("Invalid immutable-head batch size")
    arguments = ",".join(f"$h{i}:GitObjectID!" for i in range(count))
    fields = "\n".join(f"h{i}:object(oid:$h{i}){{... on Commit{{{COMMIT}}}}}" for i in range(count))
    return (f"query($path:String!,{arguments}){{"
            'repository(owner:"lefttosolve2",name:"open-math-agents"){'
            + fields + "} rateLimit{remaining resetAt cost}}")


def valid_oid(value):
    return isinstance(value, str) and len(value) == 40 and all(c in "0123456789abcdef" for c in value)


def reported_errors(payload):
    errors = payload.get("errors") if isinstance(payload, dict) else None
    if not isinstance(errors, list):
        return {"message": str(payload.get("message", "no error details"))[:1200]} if isinstance(payload, dict) else {}
    return [{key: e[key] for key in ("type", "message", "path", "locations") if key in e}
            for e in errors[:5] if isinstance(e, dict)]


def utc():
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def response_data(payload, document, variables):
    """An absence error can only describe a queried, authenticated commit's file field."""
    if not isinstance(payload, dict) or not isinstance(payload.get("data"), dict):
        raise RuntimeError("GraphQL returned no data: " + json.dumps(reported_errors(payload))[:2400])
    data = payload["data"]
    errors = payload.get("errors", [])
    if not isinstance(errors, list):
        raise ValueError("Malformed GraphQL errors")
    if document == PAGE:
        if errors:
            raise RuntimeError("PR roster query: " + json.dumps(reported_errors(payload))[:2400])
        return data
    if variables.get("path") != PROOF:
        raise ValueError("Unexpected registered path")
    count = len(variables) - 1
    alias_names = {f"h{i}" for i in range(count)}
    batched = (1 <= count <= 20 and document == batch_query(count)
               and set(variables) == alias_names | {"path"})
    if document != CONTROL and not batched:
        raise ValueError("Unknown file query")
    for error in errors:
        at = error.get("path") if isinstance(error, dict) else None
        if (not isinstance(at, list) or error.get("type") != "NOT_FOUND" or
                error.get("message") != f"Could not resolve file for path '{PROOF}'."):
            raise RuntimeError("GraphQL file query: " + json.dumps(error)[:1800])
        if document == CONTROL and at == ["upstream", "object", "candidate"]:
            commit = data["upstream"]["object"]
            expected = variables["base"]
        elif (batched and len(at) == 3 and at[0] == "repository" and at[2] == "candidate"
              and isinstance(at[1], str) and at[1] in alias_names):
            commit = data["repository"][at[1]]
            expected = variables[at[1]]
        else:
            raise ValueError("Missing-file error outside a queried file field")
        if (not isinstance(commit, dict) or not valid_oid(expected) or commit.get("oid") != expected
                or "candidate" not in commit or commit["candidate"] is not None):
            raise ValueError("Absent file lacks pinned commit and explicit candidate:null")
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
    for name in ("controls.json", "partial-heads.jsonl.gz", "progress.jsonl", "pr-heads.jsonl.gz",
                 "report.json", "failure.json", "partial-unresolved.jsonl"):
        (dest / name).unlink(missing_ok=True)
    control = query(CONTROL, dict(head=args.head, base=args.base, path=PROOF))
    yes, no = control["fork"]["object"], control["upstream"]["object"]
    if (not yes or yes["oid"] != args.head or not yes["candidate"]
            or yes["candidate"]["oid"] != args.blob or yes["candidate"]["path"] != PROOF
            or not no or no["oid"] != args.base or no["candidate"] is not None):
        raise ValueError("positive fork or negative upstream control failed")
    started = utc()
    controls = {"proof_path": PROOF, "started_utc": started, "positive_control": yes, "negative_control": no}
    (dest / "controls.json").write_text(json.dumps(controls) + "\n", encoding="utf-8")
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
                                    limit=limit))
            conn = data["repository"]["pullRequests"]
            past = False
            selected = []
            page_missing_start = len(missing)
            for pr in conn["nodes"]:
                if until and pr["updatedAt"] < until:
                    past = True
                    continue
                if state == "MERGED" and (not pr["mergedAt"] or pr["mergedAt"] < recent):
                    continue
                if not valid_oid(pr["baseRefOid"]) or not valid_oid(pr["headRefOid"]):
                    missing.append([label, pr["number"], pr["baseRefOid"], pr["headRefOid"]])
                    continue
                selected.append(pr)
            for start in range(0, len(selected), 20):
                group = selected[start:start + 20]
                versions = list(dict.fromkeys(pr["headRefOid"] for pr in group))
                variables = {"path": PROOF, **{f"h{i}": oid for i, oid in enumerate(versions)}}
                result = query(batch_query(len(versions)), variables)["repository"]
                by_oid = {}
                for i, oid in enumerate(versions):
                    tip = result[f"h{i}"]
                    if tip is None:
                        continue
                    if tip.get("oid") != oid:
                        raise ValueError("Immutable head OID mismatch")
                    entry = tip["candidate"]
                    if entry is not None and (entry.get("path") != PROOF or not valid_oid(entry.get("oid"))):
                        raise ValueError("Invalid immutable tree entry")
                    by_oid[oid] = None if entry is None else entry["oid"]
                checked = []
                for pr in group:
                    visited += 1
                    version = (pr["number"], pr["baseRefOid"], pr["headRefOid"])
                    if version[2] not in by_oid:
                        missing.append([label, *version])
                        continue
                    entry_oid = by_oid[version[2]]
                    row = (pr["number"], pr["baseRefName"], *version[1:], pr["state"], pr["updatedAt"], entry_oid)
                    if version in observed and observed[version][-1] != entry_oid:
                        raise ValueError("Immutable Git tree changed")
                    observed[version] = row
                    checked.append(row)
                    if entry_oid is not None:
                        hits.append([label, *row])
                with gzip.open(dest / "partial-heads.jsonl.gz", "at", encoding="utf-8") as stream:
                    for row in checked:
                        stream.write(json.dumps(row, separators=(",", ":")) + "\n")
            if len(missing) > page_missing_start:
                with (dest / "partial-unresolved.jsonl").open("a", encoding="utf-8") as stream:
                    for version in missing[page_missing_start:]:
                        stream.write(json.dumps(version, separators=(",", ":")) + "\n")
            pages += 1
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


def checked(args):
    """Persist the terminal outcome even when the first live GraphQL page fails."""
    try:
        return check(args)
    except Exception as exc:
        args.result.mkdir(parents=True, exist_ok=True)
        rows, versions, hits, digest = 0, set(), [], hashlib.sha256()
        partial = args.result / "partial-heads.jsonl.gz"
        if partial.is_file():
            with gzip.open(partial, "rb") as stream:
                for line in stream:
                    row = json.loads(line)
                    versions.add((row[0], row[2], row[3]))
                    rows += 1
                    digest.update(line)
                    if row[6] is not None:
                        hits.append(row)
        fail = {"scan_complete": False, "status": "failed", "failed_utc": utc(),
                "proof_path": PROOF, "head": args.head, "base": args.base, "blob": args.blob,
                "exception": type(exc).__name__, "message": str(exc)[:3000],
                "verified_partial_rows": rows, "verified_partial_distinct_versions": len(versions),
                "partial_rows_sha256": digest.hexdigest(), "hits_in_partial_rows": hits}
        (args.result / "failure.json").write_text(json.dumps(fail, indent=2) + "\n", encoding="utf-8")
        print("W390_EXACT_PATH_FAILURE " + json.dumps(fail, separators=(",", ":")), flush=True)
        raise


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("head")
    p.add_argument("base")
    p.add_argument("blob")
    p.add_argument("result", type=Path)
    report = checked(p.parse_args())
    raise SystemExit(0 if report["scan_complete"] else 2)
