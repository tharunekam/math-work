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
    snapshots = {"pending_excluding":{}, "errors":{}}
    endpoints = [("signed_all_authors",SITE+"/api/queue",keys)] + [
        (by,SITE+"/api/pending",dict(keys,by=by)) for by in ("tharunekam","julianibarz")]
    for label,endpoint,parameters in endpoints:
        try:
            result = get(endpoint,parameters)
            if not isinstance(result.get("earliest"),dict):
                raise ValueError("missing official earliest map")
            if label=="signed_all_authors":
                snapshots[label]=result
            else:
                snapshots["pending_excluding"][label]=result
        except Exception as err:
            snapshots["errors"][label]=str(err)
    for label,endpoint,parameters in [("public_card",SITE+"/api/problems/"+PROBLEM,None),
                                     ("public_desk",SITE+"/api/desk/board",{"problem":PROBLEM})]:
        try:
            snapshots[label]=get(endpoint,parameters)
        except Exception as err:
            snapshots["errors"][label]=str(err)
    print(json.dumps({"official_site_snapshot":snapshots}),flush=True)
    return snapshots

def historical():
    label = f'repo:{UPSTREAM} is:pr "{PROBLEM}"'
    listing = github("search/issues", {"q": label, "per_page": 100})
    if listing["incomplete_results"] or len(listing["items"]) != listing["total_count"]:
        raise ValueError("incomplete exact-identifier PR search")
    def check(row):
        n = row["number"]
        info = repository(UPSTREAM, f"pulls/{n}")
        files = []
        try:
            for pg in range(1, 32):
                page = repository(UPSTREAM, f"pulls/{n}/files", {"per_page": 100, "page": pg})
                files += [f["filename"] for f in page]
                if len(page) < 100:
                    break
            if len(files) != info["changed_files"]:
                raise ValueError("truncated diff")
            return {"pr": n, "author": row["user"]["login"], "state": info["state"], "merged_at": info["merged_at"],
                    "head": info["head"]["sha"], "changed_file_count": len(files), "exact_file": TARGET in files,
                    "coverage":"complete changed-file listing",
                    "file_manifest_sha256": hashlib.sha256(("\n".join(files)+"\n").encode()).hexdigest()}
        except Exception as err:
            repo = (info["head"].get("repo") or {}).get("full_name",UPSTREAM)
            revision = info["head"]["sha"]
            commit = repository(repo,"git/commits/"+revision)
            if commit["sha"] != revision:
                raise ValueError("unexpected PR head")
            target = source(repo,revision,TARGET)
            return {"pr":n,"author":row["user"]["login"],"state":info["state"],"merged_at":info["merged_at"],
                    "head":revision,"exact_file":target is not None,"target_blob":target and target["sha"],
                    "coverage":"exact immutable commit object and path","file_list_error":str(err)}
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
    result = {"observed_utc":now(),"problem":PROBLEM,"path":TARGET,"errors":{}}
    checkpoint = work/"quick-checkpoint.json"
    with ThreadPoolExecutor(4) as pool:
        jobs = {k:pool.submit(f) for k,f in (("site",queue),("historical_prs",historical),
                ("operations",claims),("main",main_state))}
        jobs["fork"]=pool.submit(fork_files,work)
        for key,future in jobs.items():
            try:
                result[key]=future.result()
            except Exception as err:
                result["errors"][key]=str(err)
            checkpoint.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    result["finished_utc"]=now()
    result["coverage_complete"]=not result["errors"] and not result.get("site",{}).get("errors")
    return result

def graphql(query, attempts=5, **parameters):
    args = ["gh", "api", "graphql", "-f", "query="+query]
    for k, v in parameters.items():
        if v is not None:
            args += ["-F", f"{k}={v}"]
    for attempt in range(attempts):
        result = subprocess.run(args, capture_output=True, text=True)
        if result.returncode == 0:
            body = json.loads(result.stdout)
            if not body.get("errors"):
                return body["data"]
        if attempt + 1 < attempts:
            time.sleep(2 ** attempt * 3)
    raise ValueError("GitHub GraphQL coverage error: " + (result.stdout + result.stderr)[-750:])

def sweep(work):
    # The registered target is absent on the canonical base. Inspecting the
    # exact path in each immutable PR head also includes oversized batch diffs.
    query = """query($after:String,$pageSize:Int!){
      repository(owner:"lefttosolve2",name:"open-math-agents"){
        pullRequests(states:OPEN,baseRefName:"main",first:$pageSize,after:$after,orderBy:{field:CREATED_AT,direction:DESC}){
          totalCount pageInfo{hasNextPage endCursor}
          nodes{number headRefOid createdAt author{login} headRepository{nameWithOwner}}
        }
      }
      rateLimit{remaining resetAt}
    }"""
    after, checked, first_count = None, 0, None
    inventory, hits, seen = [], [], set()
    unreadable = []
    digest = hashlib.sha256()
    checkpoint = work / "sweep-checkpoint.json"
    result = {"began_utc":now(), "target":TARGET, "coverage_complete":False}
    page_size = 100

    def save():
        result.update({"distinct_all_author_open_prs":checked, "exact_file_hits":hits,
                       "inventory_sha256":digest.hexdigest(), "after":after,
                       "unreadable_heads":unreadable,
                       "immutable_pr_head_inventory":inventory})
        checkpoint.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")

    def wait_for_limit(data):
        rate = data.get("rateLimit")
        if not rate or rate["remaining"] > 5:
            return
        reset = datetime.fromisoformat(rate["resetAt"].replace("Z","+00:00")).timestamp()
        print("Waiting for the native GraphQL quota to reset", flush=True)
        while time.time() < reset + 2:
            time.sleep(min(50, reset + 2 - time.time()))

    def record(pr, commit, blob):
        nonlocal checked
        revision = pr["headRefOid"]
        if (commit.get("oid") or commit.get("sha")) != revision:
            raise ValueError("wrong immutable PR head")
        file_blob = (blob.get("oid") or blob.get("sha")) if blob else None
        entry = [pr["number"], revision, file_blob]
        inventory.append(entry)
        digest.update((json.dumps(entry)+"\n").encode())
        if file_blob:
            hits.append({"pr":pr["number"],"head":revision,"blob":file_blob,
                         "author":(pr["author"] or {}).get("login"),"created":pr["createdAt"]})
        checked += 1
        seen.add(pr["number"])

    def read_origin(pr):
        fork = pr["headRepository"]
        if not fork:
            raise ValueError("unavailable immutable head for PR "+str(pr["number"]))
        repo = fork["nameWithOwner"]
        revision = pr["headRefOid"]
        commit = repository(repo, "git/commits/"+revision)
        blob = source(repo, revision, TARGET)
        record(pr, commit, blob)

    def inspect(prs):
        clauses = []
        for index, pr in enumerate(prs):
            revision = pr["headRefOid"]
            clauses.extend([f'c{index}:object(expression:"{revision}"){{oid}}',
                            f'f{index}:object(expression:"{revision}:{TARGET}"){{oid}}'])
        try:
            bodies = graphql('query{repository(owner:"lefttosolve2",name:"open-math-agents"){' +
                             " ".join(clauses) + '} rateLimit{remaining resetAt}}', attempts=1)
            objects = bodies["repository"]
        except (ValueError, KeyError, TypeError) as err:
            if len(prs) > 1:
                size = max(1, len(prs)//4)
                print(f"Splitting failed {2*len(prs)}-alias immutable-head query",flush=True)
                for offset in range(0, len(prs), size):
                    inspect(prs[offset:offset+size])
            else:
                try:
                    read_origin(prs[0])
                except Exception as origin_error:
                    unreadable.append({"pr":prs[0]["number"], "head":prs[0]["headRefOid"],
                                       "graphql_error":str(err),"origin_error":str(origin_error)})
                    seen.add(prs[0]["number"])
                save()
            return
        for index, pr in enumerate(prs):
            try:
                commit = objects["c"+str(index)]
                blob = objects["f"+str(index)]
                if commit:
                    record(pr, commit, blob)
                else:
                    read_origin(pr)
            except Exception as err:
                unreadable.append({"pr":pr["number"],"head":pr["headRefOid"],"error":str(err)})
                seen.add(pr["number"])
            save()
        wait_for_limit(bodies)

    try:
        while True:
            try:
                data = graphql(query, after=after, pageSize=page_size)
            except ValueError:
                if page_size <= 20:
                    raise
                page_size = 20
                data = graphql(query, after=after, pageSize=page_size)
            conn = data["repository"]["pullRequests"]
            if first_count is None:
                first_count = conn["totalCount"]
                result["reported_open_prs_at_start"] = first_count
            wait_for_limit(data)
            prs = [p for p in conn["nodes"] if p["number"] not in seen]
            inspect(prs)
            save()
            if checked % 1000 == 0:
                print(f"Inspected the exact target object in {checked} all-author PR heads",flush=True)
            if not conn["pageInfo"]["hasNextPage"]:
                break
            after = conn["pageInfo"]["endCursor"]
        result.update({"coverage_complete":not unreadable, "finished_utc":now(),
                       "refreshed_official_ledger":queue(), "canonical_final":main_state()})
    except Exception as err:
        result["error"] = str(err)
        result["finished_utc"] = now()
    result["immutable_pr_head_inventory"] = inventory
    save()
    return result

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode", choices=["quick", "sweep"])
    p.add_argument("output", type=Path)
    args = p.parse_args()
    args.output.parent.mkdir(exist_ok=True, parents=True)
    result = (quick if args.mode == "quick" else sweep)(args.output.parent.resolve())
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    if args.mode == "quick":
        print(json.dumps(result, ensure_ascii=True)[:30000], flush=True)
    else:
        print(json.dumps(result, ensure_ascii=True)[:12000], flush=True)
