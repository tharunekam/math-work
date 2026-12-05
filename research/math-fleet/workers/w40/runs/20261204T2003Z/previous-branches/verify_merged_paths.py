"""Join provider merge events to immutable submitted and canonical Git objects."""
import base64
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time

inventory = json.loads(Path(sys.argv[1]).read_text())
repo = Path(sys.argv[2])
def git(*args):
    return subprocess.check_output(["git","-C",str(repo),*args])
def object_at(ref, path):
    result=subprocess.run(["git","-C",str(repo),"rev-parse","--verify",ref+":"+path],capture_output=True,text=True)
    return result.stdout.strip() if result.returncode == 0 else None

base = git("rev-parse","HEAD").decode().strip()
assert base == inventory["canonical_main"]
rows = []
numbers = [r["number"] for r in inventory["pull_requests"]]
for start in range(0,len(numbers),25):
    refs=["+refs/pull/%d/head:refs/check/previous-%d"%(n,n) for n in numbers[start:start+25]]
    git("fetch","--no-tags","--depth=2","--filter=blob:none","origin",*refs)
for row in inventory["pull_requests"]:
    n, task = row["number"], row["target"]
    if not re.fullmatch(r"[a-zA-Z0-9_.\x27-]+",task):
        raise ValueError("unexpected canonical target")
    ref="refs/check/previous-"+str(n)
    commit=git("rev-parse",ref).decode().strip()
    possible=[d+"/"+task+".lean" for d in ("proofs","reductions","statements")]
    files=[]
    parents=git("show","-s","--format=%P",ref).decode().strip().split()
    for path in possible:
        original=object_at(ref,path)
        now=object_at(base,path)
        parent_blob=object_at(parents[0],path) if parents else None
        if original and original != parent_blob:
            files.append({"path":path,"original_blob":original,"parent_blob":parent_blob,"canonical_blob":now,
                          "identical_source":original==now})
    rows.append({"pr":n,"url":row["url"],"target":task,"merged_at":row["merged_at"],"upstream":"lefttosolve2/open-math-agents",
                 "author":row["user"],"head_commit":commit,"first_parent":parents[0] if parents else None,
                 "status":"MERGED","canonical_matches":sum(f["identical_source"] for f in files),"files":files})
live = {}
try:
    cmd=["gh","api","--method","GET","search/issues","-f","q=repo:lefttosolve2/open-math-agents author:tharunekam is:pr is:merged base:main","-F","per_page=100"]
    lookup=json.loads(subprocess.check_output(cmd,timeout=30))
    observed={x["number"] for x in lookup["items"]}
    live={"total_count":lookup["total_count"],"incomplete_results":lookup["incomplete_results"],"first_page":sorted(observed),
        "snapshot_missing_on_page":sorted(set(numbers)-observed),"new_since_snapshot_or_extra":sorted(observed-set(numbers))}
except (OSError,subprocess.SubprocessError,ValueError) as ex:
    live={"error":str(ex)}
report={"canonical_main":base,"canonical_proofs_tree":git("rev-parse","HEAD:proofs").decode().strip(),"original_snapshot_count":len(numbers),
        "live_search":live,"genuine_merge_events":len(rows),"previous_head_sources_identical_on_main":sum(r["canonical_matches"]>0 for r in rows),
        "previous_submission_paths":sum(len(r["files"]) for r in rows),"rows":rows}
raw=json.dumps(report,sort_keys=True,separators=(",",":")).encode()
Path("actual-canonical-merged-proofs.json").write_bytes(raw)
for i in range(0,len(raw),7500):
    print("W40_REAL_MERGES_%03d="%(i//7500)+base64.b64encode(raw[i:i+7500]).decode())
print("W40_REAL_MERGES_SHA256="+hashlib.sha256(raw).hexdigest())
print("Matched",report["previous_head_sources_identical_on_main"],"of",len(numbers),"genuine merge events")
