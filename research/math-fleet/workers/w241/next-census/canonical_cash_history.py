"""Trace published proofs and reductions through every canonical-main snapshot since the cutoff."""
from datetime import datetime, timezone
from pathlib import Path
import gzip
import json
import re
import subprocess
import time
from cash_handoff_branches import census

SINCE = "2026-12-03T00:00:00Z"
FLOOR = int(datetime.fromisoformat(SINCE).timestamp())
repo = Path("history.git")
out = Path("history"); out.mkdir(exist_ok=True)
state = {"complete":False,"since":SINCE,"command":"actual upstream first-parent Git trees, including the last pre-cutoff snapshot"}
def persist(name, obj):
    b=json.dumps(obj,separators=(",",":")).encode()
    (out/(name+".json.gz")).write_bytes(gzip.compress(b,mtime=0))
def git(*args):
    return subprocess.check_output(["git","-C",str(repo),*args],timeout=900)
def tables(ids):
    census.fetch(repo,ids,remote=census.UPSTREAM)
    return census.objects(repo,ids)
def main():
    tip=census.list_refs(census.UPSTREAM,["main"])["refs/heads/main"]
    state["head"]=tip
    census.init_repo(repo,census.UPSTREAM)
    git("-c","protocol.version=2","fetch","--quiet","--no-tags","--filter=tree:0","--shallow-since="+SINCE,"origin",tip)
    for rounding in range(12):
        history=git("rev-list","--timestamp","--first-parent",tip).decode().splitlines()
        chain=[(int(t),h) for t,h in (line.split() for line in history)]
        at=next((i for i,(t,h) in enumerate(chain) if t<FLOOR),None)
        print("Canonical first-parent coverage",len(chain),chain[-1],flush=True)
        if at is not None:
            chain=chain[:at+1]
            break
        before=len(chain)
        git("-c","protocol.version=2","fetch","--quiet","--no-tags","--filter=tree:0","--deepen=2048","origin",tip)
        after=int(git("rev-list","--first-parent","--count",tip))
        if after<=before:
            # A clone provider may impose a shallow boundary even on an exact fetch.
            # The raw Git commit records its real parent; fetch that parent by identity.
            boundary=chain[-1][1]
            raw=next(census.objects(repo,[boundary]))[1].split(b"\n\n",1)[0]
            parents=[line.split()[1].decode() for line in raw.splitlines() if line.startswith(b"parent ")]
            if not parents:break
            basic=git("rev-parse","--git-dir").decode().strip()
            import os
            shallow=repo/"shallow"
            census.fetch(repo,[parents[0]],commits=True,remote=census.UPSTREAM)
            if not shallow.exists():raise ValueError("canonical history remained truncated")
            lines=shallow.read_text().splitlines()
            if boundary not in lines:raise ValueError("unexplained Git traversal boundary")
            shallow.write_text("".join(x+"\n" for x in lines if x!=boundary))
    else:raise ValueError("coherent canonical history cutoff was not reached")
    if chain[-1][0]>=FLOOR:raise ValueError("canonical history starts after requested cutoff")
    rows={}
    for h,raw in census.objects(repo,[h for _,h in chain]):
        headers=raw.split(b"\n\n",1)[0].splitlines()
        rows[h]=(headers[0].split()[1].decode(),next((line.split()[1].decode() for line in headers if line.startswith(b"parent ")),None))
    for (_,h),(_,prev) in zip(chain,chain[1:]):
        if rows[h][1]!=prev:raise ValueError("chain lost a first-parent edge")
    state["snapshots"]=len(chain);state["oldest"]=chain[-1]
    persist("chain",{"current":tip,"oldest_first":list(reversed(chain))})
    roots={h:root for h,(root,_) in rows.items()}
    folders={}
    for root,raw in tables(set(roots.values())):
        folders[root]={n:h for _,n,h in census.tree_entries(raw) if n in {"proofs","reductions"}}
    dirs={key for values in folders.values() for key in values.values()}
    state["distinct_submission_trees"]=len(dirs)
    persist("progress",state)
    print("Extracting",len(dirs),"unique submission directory trees",flush=True)
    targets=sorted(census.ANCESTORS)
    pat=b"|".join(re.escape(v.encode()) for v in targets)
    rg=re.compile(rb"(?:100644|100755|120000|160000) ((?:"+pat+rb")(?:\.R[0-9]+)?\.lean)\x00(.{20})",re.S)
    names={}
    ordered=sorted(dirs)
    for index in range(0,len(ordered),100):
        for h,raw in tables(ordered[index:index+100]):
            d={}
            for mat in rg.finditer(raw):
                name=mat[1].decode()
                if name in d:raise ValueError("duplicate name in Git tree")
                d[name]=mat[2].hex()
            names[h]=d
        state["trees_scanned"]=len(names)
        if index%500==0:
            persist("progress",state);print("Read actual directories",len(names),"/",len(dirs),flush=True)
    prior=None;changes=[];start_files={}
    for stamp,h in reversed(chain):
        scope={directory+"/"+p:blob for directory,tr in folders[roots[h]].items() for p,blob in names[tr].items()}
        if prior is None:start_files=scope
        else:
            diff={p:[prior.get(p),scope.get(p)] for p in set(prior)|set(scope) if prior.get(p)!=scope.get(p)}
            if diff:changes.append([stamp,h,diff])
        prior=scope
    state.update(complete=True,changes=changes,initial_files=start_files,current_files=prior,targets=targets)
    persist("canonical-history",state)
    for target in targets:
        p="proofs/"+target+".lean"
        print("CANONICAL",target,"current",prior.get(p),"proof history changes",sum(p in ed for _,_,ed in changes),flush=True)
    print("Canonical completion",len(chain),"real snapshots",len(dirs),"distinct directories",len(changes),"relevant changes",flush=True)
try:
    main()
finally:
    persist("progress",state)
