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
git_prefix = "research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/edge-order/remaining159"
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

base = source/"edge-order"
targets = json.loads((base/"targets-191.json").read_bytes())
rs = json.loads(roster.read_bytes())
assert len(rs)==2191 and sha(roster.read_bytes())=="31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612"
assert sha(formula.read_bytes())=="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
assert len(targets)==191 and len({t["id"] for t in targets})==191
old=json.loads((base/"lookahead-c-union.json").read_bytes())
known=set(old["ids"])
assert len(known)==1214
for t in targets: assert rs[t["id"]]==t["guard"]
untested=targets[32:]
assert len(untested)==159 and not ({t["id"] for t in untested}&known)
mine=untested[shard::4]
dest=work/"checked"
dest.mkdir(exist_ok=True)
exe=work/"hit"
subprocess.run(["g++","-O3","-march=native","-std=c++20",str(source/"search.cpp"),"-o",str(exe)],check=True)
staged=work/"my-targets.json"
staged.write_text(json.dumps(mine)+"\n")
success=[]
bounded=[]
commits=[]
for start in range(0,len(mine),6):
    batch=mine[start:start+6]
    subprocess.run([sys.executable,str(base/"search.py"),str(formula),str(roster),str(staged),str(exe),str(base/"check.cjs"),str(dest),"--seconds",str(seconds),"--policy","lookahead","--start",str(start),"--limit",str(len(batch))],check=True)
    tranche=work/("block-"+str(start//6)+".zip")
    entries=[]
    with zipfile.ZipFile(tranche,"w",zipfile.ZIP_DEFLATED) as z:
        for t in batch:
            i=t["id"]; name=str(i)+"-lookahead"
            receipt=(dest/(name+".json")).read_bytes()
            r=json.loads(receipt)
            assert r["id"]==i and r["guard"]==rs[i]
            z.writestr(name+".json",receipt)
            row={"id":i,"exit":r["exit"],"receipt_sha256":sha(receipt)}
            if r["exit"]==20:
                n=name+".u16.gz"; b=(dest/n).read_bytes(); u=gzip.decompress(b)
                assert sha(b)==r["gzip_sha256"] and sha(u)==r["raw_sha256"] and len(u)==2*r["replayed"]["nodes"]
                z.writestr(n,b);row.update(r["replayed"],raw_sha256=sha(u));success.append(i)
            elif r["exit"]==0 or (r["exit"]==-6 and "bounded proof output exceeded" in r["stderr"]):
                bounded.append(i)
            elif r["exit"]==10 and "satisfying_model" in r:
                row["original_model"]=r["satisfying_model"]
                raise RuntimeError("Explicit verified countermodel: "+json.dumps(row))
            else:
                raise RuntimeError(json.dumps(r))
            entries.append(row)
    name="b"+str(start//6)
    doc={"run":os.environ["GITHUB_RUN_ID"],"source":os.environ["GITHUB_SHA"],"shard":shard,"block":name,"seconds":seconds,"prior":1214,"roster_sha256":sha(roster.read_bytes()),"formula_sha256":sha(formula.read_bytes()),"entries":entries,"archive_sha256":sha(tranche.read_bytes())}
    k=len([r for r in entries if r["exit"]==20])
    commit=publish(name,{"checked.zip":tranche.read_bytes(),"index.json":(json.dumps(doc,indent=2)+"\n").encode()},"W117: independently replay "+str(k)+" new signed W02 guard tapes in reordered-edge shard "+str(shard)+"/"+name)
    commits.append([name,commit]);print(name,commit,k,flush=True)
assert set(success).isdisjoint(bounded) and set(success)|set(bounded)=={t["id"] for t in mine}
final={"run":os.environ["GITHUB_RUN_ID"],"source":os.environ["GITHUB_SHA"],"shard":shard,"assigned":[t["id"] for t in mine],"replayed":success,"bounded":bounded,"commits":commits}
(work/"complete.json").write_text(json.dumps(final,indent=2)+"\n")
print(publish("complete",{"index.json":(work/"complete.json").read_bytes()},"W117: reconcile the complete "+str(len(mine))+"-guard reordered original-edge shard "+str(shard)))
