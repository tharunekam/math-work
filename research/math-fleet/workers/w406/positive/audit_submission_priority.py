"""Check the actual signed ledger and all-author GitHub priority for the W406 H2 proof."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import Request, urlopen

UPSTREAM = "lefttosolve2/open-math-agents"
FORK = "tharunekam/open-math-agents"
WORK = "tharunekam/math-work"
PROBLEM = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2"
TARGET = "proofs/" + PROBLEM + ".lean"
PARENT = "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.lean"
REGISTERED = "bd7372a47655ec889d6718a5e4da5d66dc341ad2"
SITE = "https://lefttosolve.com"

def now():
    return datetime.now(timezone.utc).isoformat()

def get(url, fields=None, token=None, missing=False):
    if fields:
        url += "?" + urlencode(fields)
    headers = {"User-Agent": "math-work-registered-H2-submission-audit", "Accept": "application/json"}
    if token:
        headers["Authorization"] = "Bearer " + token
    for attempt in range(4):
        try:
            with urlopen(Request(url, headers=headers), timeout=45) as response:
                return json.load(response)
        except HTTPError as e:
            if missing and e.code == 404:
                return None
            if e.code not in (429, 500, 502, 503, 504) or attempt == 3:
                raise
            time.sleep(2 ** attempt * 2)

def github(path, fields=None, missing=False):
    return get("https://api.github.com/" + path, fields, os.environ["GH_TOKEN"], missing)

def repository(repo, path, fields=None, missing=False):
    return github("repos/" + repo + "/" + path, fields, missing)

def source(repo, ref, path):
    return repository(repo, "contents/" + path, {"ref": ref}, missing=True)

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def fork_files(work):
    bare = work / "fork.git"
    git("init", "--bare", "-q", str(bare))
    git("-C", str(bare), "fetch", "-q", "--no-tags", "--depth=1", "--filter=blob:none",
        "https://github.com/" + FORK + ".git", "+refs/heads/*:refs/heads/snap/*")
    refs = git("-C", str(bare), "for-each-ref", "--format=%(refname) %(objectname)", "refs/heads/snap").splitlines()
    matches = []
    for line in refs:
        name, sha = line.split()
        found = git("-C", str(bare), "ls-tree", sha, "--", TARGET)
        if found:
            matches.append({"ref": name, "head": sha, "file": found})
    return {"head_count": len(refs), "head_inventory_sha256": hashlib.sha256(("\n".join(refs) + "\n").encode()).hexdigest(),
            "exact_file_hits": matches}

def queue():
    keys = {"view": "earliest", "paths": TARGET}
    signed = get(SITE + "/api/queue", keys)
    # The published implementation EXCLUDES the supplied author. The union of
    # these two views covers every author, including tharunekam and julianibarz.
    pending = {by: get(SITE + "/api/pending", {**keys, "by": by}) for by in ("tharunekam", "julianibarz")}
    if any(not isinstance(r.get("earliest"), dict) for r in [signed, *pending.values()]):
        raise ValueError("missing public priority maps")
    card = get(SITE + "/api/problems/" + PROBLEM)
    desk = get(SITE + "/api/desk/board", {"problem": PROBLEM})
    return {"signed_all_authors": signed, "pending_excluding": pending,
            "public_card": {k: card.get(k) for k in ("id", "kind", "proofFile", "solution", "prize", "liveAgents")},
            "public_desk": {k: desk.get(k) for k in ("boardEnabled", "team", "notes")}}

def historical():
    label = f'repo:{UPSTREAM} is:pr "{PROBLEM}"'
    listing = github("search/issues", {"q": label, "per_page": 100})
    if listing["incomplete_results"] or len(listing["items"]) != listing["total_count"]:
        raise ValueError("incomplete exact-identifier PR search")
    def check(row):
        n = row["number"]
        info = repository(UPSTREAM, f"pulls/{n}")
        files = []
        for pg in range(1, 32):
            page = repository(UPSTREAM, f"pulls/{n}/files", {"per_page": 100, "page": pg})
            files += [f["filename"] for f in page]
            if len(page) < 100:
                break
        if len(files) != info["changed_files"]:
            raise ValueError(f"PR {n} changed-file listing was truncated")
        return {"pr": n, "author": row["user"]["login"], "state": info["state"], "merged_at": info["merged_at"],
                "head": info["head"]["sha"], "changed_file_count": len(files), "exact_file": TARGET in files,
                "file_manifest_sha256": hashlib.sha256(("\n".join(files)+"\n").encode()).hexdigest()}
    with ThreadPoolExecutor(3) as pool:
        return list(pool.map(check, listing["items"]))

def main_state():
    head = repository(UPSTREAM, "git/ref/heads/main")["object"]["sha"]
    parent = source(UPSTREAM, head, PARENT)
    target = source(UPSTREAM, head, TARGET)
    history = repository(UPSTREAM, "commits", {"sha": head, "path": TARGET, "per_page": 1})
    return {"canonical": head, "target_blob": target and target["sha"], "parent": parent["sha"],
            "parent_matches": parent["sha"] == REGISTERED, "canonical_path_history": [c["sha"] for c in history]}

def claims():
    import base64
    def decoded(ref, p):
        raw = source(WORK, ref, p)
        return raw["sha"], json.loads(base64.b64decode(raw["content"]))
    ref = repository(WORK, "git/ref/heads/agent-operations")["object"]["sha"]
    sha, ctl = decoded(ref, "research/agent-operations/CONTROL.json")
    old_blob, old = decoded("research/math-fleet/w114", "research/math-fleet/workers/w114/CLAIM.json")
    worker_blob, worker = decoded("research/math-fleet/w406", "research/math-fleet/workers/w406/CLAIM.json")
    return {"control_ref": ref, "control_blob": sha, "current_registry": ctl["tasks"]["lefttosolve:" + PROBLEM],
            "original_w114_claim": {k: old.get(k) for k in ("worker", "operations_generation", "run_id", "expires_at", "status")},
            "original_w114_blob": old_blob, "w406_claim_blob": worker_blob,
            "recorded_w114_final_expiry": worker["prior_lease_expired"], "w406_original_w114_commit": worker["original_commit"]}

def quick(work):
    with ThreadPoolExecutor(4) as pool:
        jobs = {k: pool.submit(f) for k, f in (("site", queue), ("historical_prs", historical),
                ("operations", claims), ("main", main_state))}
        jobs["fork"] = pool.submit(fork_files, work)
        result = {k: v.result() for k, v in jobs.items()}
    result.update({"observed_utc": now(), "problem": PROBLEM, "path": TARGET})
    return result

def graphql(query, **parameters):
    args = ["gh", "api", "graphql", "-f", "query="+query]
    for k, v in parameters.items():
        if v is not None:
            args += ["-F", f"{k}={v}"]
    for attempt in range(5):
        result = subprocess.run(args, capture_output=True, text=True)
        if result.returncode == 0:
            body = json.loads(result.stdout)
            if not body.get("errors"):
                return body["data"]
        if attempt < 4:
            time.sleep(2 ** attempt * 3)
    raise ValueError("GitHub GraphQL coverage error: " + (result.stdout + result.stderr)[-750:])

def sweep(work):
    query = """query($after:String,$pageSize:Int!){
      repository(owner:"lefttosolve2",name:"open-math-agents"){
        pullRequests(states:OPEN,baseRefName:"main",first:$pageSize,after:$after,orderBy:{field:CREATED_AT,direction:DESC}){
          totalCount pageInfo{hasNextPage endCursor}
          nodes{number changedFiles headRefOid createdAt author{login}
            files(first:100){nodes{path} pageInfo{hasNextPage endCursor}}}
        }
      }
      rateLimit{remaining resetAt}
    }"""
    more = """query($n:Int!,$after:String!){
      repository(owner:"lefttosolve2",name:"open-math-agents"){pullRequest(number:$n){
          files(first:100,after:$after){nodes{path} pageInfo{hasNextPage endCursor}}
      }} }"""
    after, hits, checked, paths, seen, first_count, start = None, [], 0, 0, set(), None, now()
    digest = hashlib.sha256()
    while True:
        data = graphql(query, after=after, pageSize=100)
        conn = data["repository"]["pullRequests"]
        if first_count is None:
            first_count = conn["totalCount"]
        for pr in conn["nodes"]:
            n = pr["number"]
            if n in seen:
                continue
            seen.add(n)
            fs = pr["files"]
            names = [r["path"] for r in fs["nodes"]]
            while fs["pageInfo"]["hasNextPage"]:
                fs = graphql(more, n=n, after=fs["pageInfo"]["endCursor"])["repository"]["pullRequest"]["files"]
                names.extend(r["path"] for r in fs["nodes"])
            if len(names) != pr["changedFiles"]:
                # GitHub caps extremely large diffs. Querying the exact nominated head path
                # also detects a protected file whose diff fell beyond that cap.
                target = source(UPSTREAM, pr["headRefOid"], TARGET)
                if target and TARGET not in names:
                    names.append(TARGET)
            if TARGET in names:
                hits.append({"pr": n, "head": pr["headRefOid"], "author": (pr["author"] or {}).get("login"),
                             "created": pr["createdAt"]})
            digest.update((str(n) + " " + pr["headRefOid"] + " " + "\t".join(names) + "\n").encode())
            checked += 1
            paths += len(names)
        if checked % 1000 == 0:
            print(f"Read all visible changed files of {checked} open upstream PRs ({paths} paths)", flush=True)
        if not conn["pageInfo"]["hasNextPage"]:
            break
        after = conn["pageInfo"]["endCursor"]
    return {"began_utc": start, "finished_utc": now(), "reported_open_prs_at_start": first_count,
            "distinct_all_author_open_prs": checked, "observed_changed_paths": paths,
            "inventory_sha256": digest.hexdigest(), "exact_file_hits": hits, "target": TARGET,
            "refreshed_official_ledger": queue(), "canonical_final": main_state()}

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["quick", "sweep"])
    p.add_argument("output", type=Path)
    args = p.parse_args()
    args.output.parent.mkdir(exist_ok=True, parents=True)
    result = (quick if args.mode == "quick" else sweep)(args.output.parent.resolve())
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    if args.mode == "quick":
        print(json.dumps({k: result[k] for k in ("site", "main", "operations", "historical_prs", "fork")}, ensure_ascii=True)[:28000], flush=True)
    else:
        print(json.dumps(result, ensure_ascii=True)[:12000], flush=True)
