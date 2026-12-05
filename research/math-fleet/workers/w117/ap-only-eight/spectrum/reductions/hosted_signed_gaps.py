"""Search only current, exact W02 historical gaps. Recheck every retained tape before publishing a tranche."""
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import urllib.error
import urllib.request
import zipfile

sha = lambda b: hashlib.sha256(b).hexdigest()
source, formula, roster, work = map(Path, sys.argv[1:5])
shard = int(sys.argv[5])
seconds = int(sys.argv[6])
work = work.resolve()
work.mkdir(parents=True, exist_ok=True)
git_prefix = "research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/primary1078-pass1"
branch = "research/math-fleet/w117-chunks"
repo = os.environ["GITHUB_REPOSITORY"]
api = "https://api.github.com/repos/" + repo
auth = {"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept":"application/vnd.github+json"}
def request(route, data=None, method=None):
    raw = None if data is None else json.dumps(data).encode()
    req = urllib.request.Request(api+route, data=raw, method=method, headers=auth)
    for retry in range(4):
        try:
            with urllib.request.urlopen(req, timeout=90) as response:
                return json.load(response)
        except urllib.error.HTTPError as error:
            if error.code < 500 or retry == 3: raise
            time.sleep(2**retry)
def blob(raw):
    result = request("/git/blobs", {"encoding":"base64","content":base64.b64encode(raw).decode()})["sha"]
    assert result == hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    return result
def publish(name, files, title):
    entries = [dict(path=git_prefix+"/s"+str(shard)+"/"+name+"/"+path, mode="100644",type="blob",sha=blob(raw)) for path,raw in files.items()]
    for retry in range(12):
        head = request("/git/ref/heads/"+branch)["object"]["sha"]
        parent = request("/git/commits/"+head)["tree"]["sha"]
        tree = request("/git/trees",{"base_tree":parent,"tree":entries})["sha"]
        if tree == parent: return head
        commit = request("/git/commits",{"message":title,"tree":tree,"parents":[head]})["sha"]
        try:
            new = request("/git/refs/heads/"+branch,{"sha":commit,"force":False},"PATCH")
            assert new["object"]["sha"] == commit
            return commit
        except urllib.error.HTTPError as err:
            if err.code not in (409,422) or retry==11: raise
            time.sleep(min(1+retry,11))

baseline = json.loads((source/"global-primary-1078-and-union-1188.json").read_bytes())
rs = json.loads(roster.read_bytes())
assert len(rs)==2191 and sha(roster.read_bytes())==baseline["roots_sha256"]=="31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612"
assert sha(formula.read_bytes())=="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
known=set(baseline["combined_ids"])
assert len(known)==1188 and baseline["primary_pin"]=="026ff2385bf0b5313db12bcccd61d515ef684b38"
all_ids = [i for i in range(2191) if (500<=i<1200 or 1800<i<2191) and i not in known]
assert len(all_ids)==617 and 0<=shard<8
# Interleaving guard depths distributes the difficult roots across all runners.
all_ids.sort(key=lambda i:(-len(rs[i]),i))
mine=all_ids[shard::8]
old_mine = mine.copy()
if os.environ.get("W117_RECOVERY_BASELINE"):
    recovered = source/os.environ["W117_RECOVERY_BASELINE"]
    body = recovered.read_bytes()
    assert sha(body) == os.environ["W117_RECOVERY_BASELINE_SHA256"]
    updated = json.loads(body)
    known.update(updated["ids"])
    mine = [i for i in mine if i not in known]
    git_prefix += "/recovery-" + str(os.environ["W117_PRIOR_FAILED_JOB"])
if os.environ.get("W117_UNVISITED_PLAN"):
    raw_plan = (source / os.environ["W117_UNVISITED_PLAN"]).read_bytes()
    assert sha(raw_plan) == os.environ["W117_UNVISITED_PLAN_SHA256"]
    plan = json.loads(raw_plan)
    worker = plan["workers"][str(shard)]
    assert str(worker["job"]) == os.environ["W117_PRIOR_FAILED_JOB"]
    assert worker["assigned"] == old_mine
    assert old_mine[:len(worker["attempted"])] == worker["attempted"]
    never_attempted = set(old_mine[len(worker["attempted"]):])
    mine = [i for i in mine if i in never_attempted]
    assert mine == worker["unseen"]
dest=work/"checked"
dest.mkdir(exist_ok=True)
exe=work/"hit"
subprocess.run(["g++","-O3","-std=c++20",str(source/"search.cpp"),"-o",str(exe)],check=True)
successful=[]
limited=[]
checkpoints=[]
failed=[]
models=[]
for start in range(0,len(mine),12):
    here=mine[start:start+12]
    attempted=subprocess.run([sys.executable,str(source/"signed_native.py"),str(formula),str(roster),str(exe),str(dest),*map(str,here),"--seconds",str(seconds)],check=False)
    tranche=work/("block-"+str(start//12)+".zip")
    members=[]
    with zipfile.ZipFile(tranche,"w",zipfile.ZIP_DEFLATED) as z:
        for i in here:
            name=str(i)+".json"
            receipt_file=dest/name
            if not receipt_file.is_file():
                failed.append(i)
                members.append({"id":i,"outcome":"missing-producer-receipt","producer_exit":attempted.returncode})
                continue
            raw=receipt_file.read_bytes()
            receipt=json.loads(raw)
            assert receipt["id"]==i and receipt["guard"]==rs[i]
            z.writestr(name,raw)
            summary={"id":i,"exit":receipt["exit"],"receipt_sha256":sha(raw)}
            if receipt["exit"]==20:
                n=str(i)+".u16.gz"; b=(dest/n).read_bytes(); u=gzip.decompress(b)
                assert sha(b)==receipt["gzip_sha256"] and sha(u)==receipt["raw_sha256"] and len(u)==2*receipt["checked"]["nodes"]
                z.writestr(n,b)
                summary.update(receipt["checked"],raw_sha256=sha(u));successful.append(i)
            elif receipt["exit"]==0:
                limited.append(i)
            elif receipt["exit"]==10:
                assert "satisfying_red" in receipt
                models.append(i)
                summary["satisfying_red"]=receipt["satisfying_red"]
            else:
                failed.append(i)
                summary["stderr"]=receipt.get("stderr","")
                summary["outcome"]="unexpected-producer-exit"
            members.append(summary)
    doc={"run":os.environ["GITHUB_RUN_ID"],"source":os.environ["GITHUB_SHA"],"baseline_commit":"3a6b65cf4a95af6ca10903bb4011d1ac63d0abd5","prior_known":1188,"shard":shard,"block":start//12,"case_limit_seconds":seconds,"formula_sha256":sha(formula.read_bytes()),"signed_guard_roster":sha(roster.read_bytes()),"members":members,"archive_sha256":sha(tranche.read_bytes())}
    name="b"+str(start//12)
    checked=len([v for v in members if v["exit"]==20])
    # Each archived block contains actual searches, including precise native limits for unfinished guards.
    new=publish(name,{"checked.zip":tranche.read_bytes(),"index.json":(json.dumps(doc,indent=2)+"\n").encode()},"W117: "+str(checked)+" signed original guard proofs from "+str(len(here))+" previously uncovered cases, shard "+str(shard)+"/"+name)
    checkpoints.append([name,new])
    print(name,new,checked,"new exclusions",flush=True)
final={"baseline":"3a6b65cf4a95af6ca10903bb4011d1ac63d0abd5","source_pin":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"shard":shard,"assigned":mine,"checked":successful,"bounded":limited,"time_limited":limited,"producer_failures":failed,"satisfying_models":models,"commits":checkpoints,"original_shard_assignments":old_mine}
assert len(successful)+len(limited)+len(failed)+len(models)==len(set(mine))
assert set(successful)|set(limited)|set(failed)|set(models)==set(mine)
(work/"complete.json").write_text(json.dumps(final,indent=2)+"\n")
print(publish("complete",{"index.json":(work/"complete.json").read_bytes()},"W117: reconcile shard "+str(shard)+" against all allocated, previously open W02 signed guards"))

if failed:
    raise SystemExit("Unexpected producer exits or missing receipts were archived for: "+str(failed))
