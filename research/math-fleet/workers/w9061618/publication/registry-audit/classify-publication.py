"""Classify the complete verified publication manifest against official Git and filing order."""
import concurrent.futures
import datetime
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import time
import urllib.parse
import urllib.request

out=pathlib.Path("opportunities")
out.mkdir(exist_ok=True)
def git(repo,*args):
    return subprocess.check_output(["git","-C",repo,*args])
def obj(repo,path):
    return git(repo,"show","HEAD:"+path)
def digest(b):
    return hashlib.sha256(b).hexdigest()
def blob(b):
    return hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
def load(repo,path):
    return json.loads(obj(repo,path))
def graph(paths):
    result={}
    paths=sorted(paths)
    for a in range(0,len(paths),36):
        raw=git("official","ls-tree","-z","-r","HEAD","--",*paths[a:a+36])
        for rec in raw.split(b"\0"):
            if rec:
                meta,p=rec.split(b"\t",1)
                mode,t,sha=meta.split()
                assert (mode,t)==(b"100644",b"blob")
                result[p.decode()]=sha.decode()
    return result

manifest=load("registry","verification/oma-publication/ready.json")
hold=load("registry","verification/oma-publication/batch-holds.json")["files"]
historical=load("audit","research/math-fleet/workers/w9061618/publication/registry-audit/current-canonical-155.json")
prior=load("audit","research/math-fleet/workers/w9061618/publication/registry-audit/official-150-folders-first-party.json")["batches"]
first={kind:{} for kind in ("signed","public-other","public-including-owner")}
for _,timestamp,batch in prior:
    for name,values in batch.items():
        first[name].update(values)
entries={r["path"]:r for r in manifest["files"]}
assert len(entries)==150
groups={p:group for group in manifest["submission_groups"]+manifest["paired_submissions"] for p in group}
old_pr={r["path"]:r.get("previous_earliest_public",{}).get("pr") for r in historical["rows"]}
proofs={}
paths=set(entries)
for p,r in entries.items():
    raw=obj("registry",r["receipt"])
    assert digest(raw)==r["receipt_sha256"]
    verdict=json.loads(raw)
    assert verdict["verdict"]=="accepted" and verdict["file"]==p
    prereq=verdict.get("prerequisite")
    if prereq:
        paths.add(prereq)
    body=p.split("/",1)[1][:-5]
    parts=re.split(r"(?=\.(?:H|R)\d+(?:\.|$))",body)
    # Preserve the root name with its literal variants and notation.
    ancestors=["proofs/"+"".join(parts[:i])+".lean" for i in range(1,len(parts)+1)]
    proofpaths=[v for v in ancestors if v!=p]
    paths.update(proofpaths)
    proofs[p]={"path":p,"blob":r["blob"],"prerequisite":prereq,"ancestors":proofpaths,"group":groups.get(p,[p])}
canonical=graph(paths)

def previous_ids(p):
    ids=set(hold.get(p,[]))
    if old_pr.get(p):
        ids.add(old_pr[p])
    for k in ("public-other","public-including-owner"):
        v=first[k].get(p,{})
        if v.get("pr"):
            ids.add(v["pr"])
    return ids
def query(url):
    req=urllib.request.Request("https://api.github.com/repos/lefttosolve2/open-math-agents/"+url,headers={
        "Accept":"application/vnd.github+json","User-Agent":"math-fleet-publication-reconciliation",
        "Authorization":"Bearer "+os.environ["GH_TOKEN"]})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req,timeout=40) as r: return json.load(r)
        except OSError:
            if attempt==2: raise
            time.sleep(2**attempt)
def pr_state(num):
    row=query(f"pulls/{num}")
    hits=[]
    if row["state"]=="open":
        for pg in range(1,(row["changed_files"]+99)//100+1):
            changes=query(f"pulls/{num}/files?per_page=100&page={pg}")
            hits.extend(v["filename"] for v in changes if v["filename"] in entries)
    return num,{"state":row["state"],"merged_at":row["merged_at"],"head":row["head"]["sha"],"author":row["user"]["login"],"open_exact_paths":hits}
all_ids=sorted(set.union(set(),*(previous_ids(p) for p in entries)))
def observed_pr(n):
    try:
        return pr_state(n)
    except (OSError,ValueError) as error:
        # Preserve unresolved PRs as holds on every affected path.
        return n,{"state":"unresolved","error":str(error),"open_exact_paths":[]}
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    prs=dict(pool.map(observed_pr,all_ids))
(out/"previous-pr-status.json").write_text(json.dumps(prs,indent=2)+"\n",encoding="utf-8")
with tempfile.TemporaryDirectory() as td:
    old,new=pathlib.Path(td)/"existing.lean",pathlib.Path(td)/"candidate.lean"
    for p,r in proofs.items():
        reg=entries[p]
        raw=obj("registry",reg["source"])
        assert digest(raw)==reg["sha256"] and blob(raw)==reg["blob"]
        r["bytes"]=len(raw)
        r["official_blob"]=canonical.get(p)
        r["ancestor_proofs"]=[{"path":a,"blob":canonical[a]} for a in r.pop("ancestors") if a in canonical]
        parent=r["prerequisite"]
        r["prerequisite_on_main"]=canonical.get(parent)
        r["expected_prerequisite"]=reg.get("prerequisite_blob")
        r["signed"]=first["signed"].get(p)
        r["public"]=first["public-including-owner"].get(p) or first["public-other"].get(p)
        r["earlier_open_exact"]=[n for n in previous_ids(p) if p in prs[n]["open_exact_paths"]]
        r["unresolved_earlier_prs"]=[n for n in previous_ids(p) if prs[n]["state"]=="unresolved"]
        reasons=[]
        if r["unresolved_earlier_prs"]: reasons.append("earlier PR lookup unresolved")
        if r["official_blob"]==reg["blob"]: reasons.append("same source on main")
        elif r["official_blob"]:
            if p.startswith("proofs/"):
                old.write_bytes(obj("official",p));new.write_bytes(raw)
                cmd=subprocess.run([sys.executable,"-I","official/tools/prooflen.py",str(old),str(new)],capture_output=True,text=True,check=False)
                r["proof_length"]=cmd.stdout.strip()
                if not r["proof_length"].startswith("shorter "):reasons.append("canonical incumbent")
            else: reasons.append("registered canonical reduction")
        if r["signed"]: reasons.append("earliest signed filing")
        if r["public"] or r["earlier_open_exact"]: reasons.append("earlier public filing")
        if r["ancestor_proofs"]: reasons.append("existing proof at an ancestor")
        if parent and r["expected_prerequisite"] and canonical.get(parent) and canonical[parent]!=r["expected_prerequisite"]:
            reasons.append("parent blob changed")
        if parent and parent not in canonical and parent not in r["group"]: reasons.append("missing external prerequisite")
        r["individual_holds"]=reasons
for p,r in proofs.items():
    holds=list(r["individual_holds"])
    for member in r["group"]:
        if member==p or member in canonical: continue
        if proofs[member]["individual_holds"]:
            holds.append("group member held")
            break
    r["outcome"]="held" if holds else "ready for fresh canonical stock and final live priority"
    r["holds"]=holds
    print("CANONICAL_QUEUE "+json.dumps({k:v for k,v in r.items() if k!="ancestors"},separators=(",",":")),flush=True)
summary={"canonical":git("official","rev-parse","HEAD").decode().strip(),"registry":git("registry","rev-parse","HEAD").decode().strip(),"priority_run":48129026411,"observed":datetime.datetime.now(datetime.timezone.utc).isoformat(),"historical_pull_requests":len(prs),"count":len(proofs),"ready":[r["path"] for r in proofs.values() if not r["holds"]],"rows":list(proofs.values())}
(out/"classification.json").write_text(json.dumps(summary,indent=2)+"\n",encoding="utf-8")
print("CANONICAL_READY "+json.dumps({k:v for k,v in summary.items() if k!="rows"},separators=(",",":")),flush=True)
