"""Read the live exact target path over every fork head and all worker claim files."""
import concurrent.futures
import json
import os
from pathlib import Path
import re
import subprocess
import sys

target="erdos-132.R2.H1.R1.H2.R1.H1"
pattern=re.compile(re.escape(target)+r"(?![.][HR]\d)")
def run(*argv, data=None, text=True):
    return subprocess.check_output(argv, input=data, text=text)
def refs(folder):
    result=run("git","-C",folder,"for-each-ref","--format=%(refname) %(objectname)","refs/remotes/scan")
    return [tuple(v.split(" ",1)) for v in result.splitlines() if v]
def read_tree(folder,commit,scope):
    data=run("git","-C",folder,"ls-tree","-r","--full-tree",commit,"--",scope)
    return [(l.split("\t")[1],l.split("\t")[0].split()[2]) for l in data.splitlines() if "\t" in l]
def repo(name,url,refspec):
    Path(name).mkdir()
    run("git","-C",name,"init","-q")
    run("git","-C",name,"remote","add","scan",url)
    run("git","-C",name,"-c","protocol.version=2","fetch","--quiet","--no-tags","--depth=1","--filter=blob:none","scan",refspec)
def print_json(kind, obj): print(kind,json.dumps(obj,ensure_ascii=False),flush=True)
repo("fork","https://github.com/tharunekam/open-math-agents.git","+refs/heads/*:refs/remotes/scan/*")
fork=refs("fork")
proof="proofs/"+target+".lean"
def audit_fork(v):
    ref,head=v
    return [ref,head,read_tree("fork",head,proof)]
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
    fres=list(pool.map(audit_fork,fork))
print_json("FORK_REFS",fres)
repo("fleet","https://github.com/tharunekam/math-work.git","+refs/heads/research/math-fleet/*:refs/remotes/scan/*")
fleet=refs("fleet")
def audit_fleet(v):
    ref,head=v
    entries=read_tree("fleet",head,"research/math-fleet")
    worker=re.search(r"/(w\d+)(?:-|$)",ref)
    own="research/math-fleet/workers/"+worker[1]+"/" if worker else ""
    candidates=[]
    for path,blob in entries:
        lower=path.lower()
        base=Path(path).name.lower()
        active=path.startswith(own) and (base.startswith(("claim","state","status","submitted","ready_for","progress","run-log")) or "/claims/" in lower)
        shared=(not lower.startswith("research/math-fleet/workers/")) and ("claim" in lower or "registry" in lower)
        if pattern.search(path) or (active or shared) and base.endswith((".json",".jsonl",".md",".csv",".tsv",".txt",".yaml",".yml")):
            candidates.append((path,blob))
    return [ref,head,candidates]
with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
    inspected=list(pool.map(audit_fleet,fleet))
blobs=sorted({b for ref,head,entries in inspected for path,b in entries})
# Prefetch every selected blob in one request, avoiding one promisor fetch per claim.
if blobs:
    run("git","-C","fleet","fetch","--quiet","--no-tags","--no-write-fetch-head","--stdin","scan",data="\n".join(blobs)+"\n")
hits={}
for blob in blobs:
    contents=run("git","-C","fleet","cat-file","blob",blob)
    matched=[l[:300] for l in contents.splitlines() if pattern.search(l)]
    if matched: hits[blob]=matched
for ref,head,entries in inspected:
    print_json("FLEET_WORKER",{"ref":ref,"sha":head,"claim_logs":len(entries),"matches":[[path,hits.get(b,[])] for path,b in entries if b in hits or pattern.search(path)]})
print_json("SUMMARY",{"fork_heads":len(fork),"fleet_heads":len(fleet),"unique_claim_blobs":len(blobs),"fork_matches":[[r,h,v] for r,h,v in fres if v],"matched_worker_blobs":hits})
