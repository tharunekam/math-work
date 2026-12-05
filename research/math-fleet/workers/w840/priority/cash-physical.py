"""Locate registered cash roots in canonical Git, submission fork tips and worker claim logs."""
from collections import Counter, defaultdict
from datetime import datetime, timezone
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess
import sys
import time

roster_path, output_path = map(Path,sys.argv[1:])
roster = json.loads(roster_path.read_bytes())
roots = {row["id"] for row in roster["records"]}
assert len(roots)==64
def cmd(args,raw=None):
    for attempt in range(3):
        r=subprocess.run(args,input=raw,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=240,env={**os.environ,'GIT_NO_LAZY_FETCH':'1','GIT_TERMINAL_PROMPT':'0'})
        if r.returncode==0:return r.stdout
        if attempt<2: time.sleep(3*(attempt+1))
    raise RuntimeError((args[:6],r.stderr[-600:]))
def git(db,*args,raw=None):
    return cmd(['git','-c','protocol.version=2','-c','fetch.negotiationAlgorithm=noop','-C',str(db),*args],raw)
def commit_tree(db,oid):
    line=git(db,"cat-file","commit",oid).split(b"\n",1)[0]
    assert re.fullmatch(rb"tree [0-9a-f]{40}",line),line
    return line[5:].decode()
def list_refs(url,pat):
    return {l.split()[1].removeprefix('refs/heads/'):l.split()[0] for l in cmd(['git','ls-remote','--heads',url,pat]).decode().splitlines()}
def has(db,h):
    return subprocess.run(['git','-C',str(db),'cat-file','-e',h],env={**os.environ,'GIT_NO_LAZY_FETCH':'1'},stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
def load_objects(db,url,ids,kind="tree"):
    # An explicitly requested tree must be included in the fetched pack.
    # blob:none includes it and its child trees. Explicit blobs use no filter.
    selection={"tree":"--filter=blob:none","blob":"--no-filter","commit":"--filter=tree:0"}[kind]
    need=[h for h in sorted(set(ids)) if not has(db,h)]
    for i in range(0,len(need),75):
        git(db,'fetch','--quiet','--no-tags','--no-write-fetch-head','--no-auto-maintenance','--recurse-submodules=no',selection,'--stdin','origin',raw=('\n'.join(need[i:i+75])+'\n').encode())
def remote_head_objects(db,url,refs,treefilter):
    cmd(['git','init','--bare','--quiet',str(db)])
    git(db,'remote','add','origin',url)
    git(db,'config','remote.origin.promisor','true')
    git(db,'config','remote.origin.partialclonefilter','blob:none')
    refspec=['+refs/heads/'+b+':refs/audit/'+b for b in refs]
    for i in range(0,len(refspec),70):
        git(db,'fetch','--quiet','--no-tags','--depth=1','--no-write-fetch-head','--no-auto-maintenance','--filter='+treefilter,'origin',*refspec[i:i+70])
    return {b:git(db,'rev-parse','refs/audit/'+b).decode().strip() for b in refs}
def entries(db,node):
    data=git(db,'ls-tree','-z',node)
    return {name.decode():(hdr.split()[1].decode(),hdr.split()[2].decode()) for line in data.split(b'\0') if line for hdr,name in [line.split(b'\t',1)]}

remote_math="https://github.com/tharunekam/math-work.git"
remote_fork="https://github.com/tharunekam/open-math-agents.git"
remote_up="https://github.com/lefttosolve2/open-math-agents.git"
result={key:{"canonical":{},"fork_changes":{},"worker_records":[]} for key in sorted(roots)}
def root_of(stem):
    root=re.split(r"\.R[1-9]\d*(?:\.|$)|\.disproof$",stem,maxsplit=1)[0]
    return root if root in roots else None
def source_roots(repo, url, heads):
    trees={b:commit_tree(repo,h) for b,h in heads.items()}
    load_objects(repo,url,trees.values())
    folders={t:{name:oid for name,(_,oid) in entries(repo,t).items() if name in ("proofs","reductions")} for t in set(trees.values())}
    subtrees={oid for row in folders.values() for oid in row.values()}
    load_objects(repo,url,subtrees)
    filtered={}
    for tree in subtrees:
        selected={}
        for name,(_,oid) in entries(repo,tree).items():
            if not name.endswith(".lean"):continue
            family=root_of(name[:-5])
            if family:selected[name]=(family,oid)
        filtered[tree]=selected
    combined={}
    for tree,dirs in folders.items():
        combined[tree]={folder+"/"+n:pair for folder,sub in dirs.items() for n,pair in filtered[sub].items()}
    return trees,combined

def read_blobs(repo,oids):
    buf=git(repo,"cat-file","--batch",raw=("\n".join(oids)+"\n").encode())
    pos=0
    for oid in oids:
        e=buf.index(b"\n",pos)
        key,kind,size=buf[pos:e].decode().split()
        assert (key,kind)==(oid,"blob")
        size=int(size)
        yield oid,buf[e+1:e+1+size]
        pos=e+size+2

def claim_values(value,parent=""):
    if isinstance(value,dict):
        for k,v in value.items():
            lookup=k.lower().replace("-","_")
            if isinstance(v,str) and lookup in ("problem","problem_id","target","target_id","claimed_problem","exact_target","original_target","formal_target","target_path","target_file","upstream_target","exact_problem","slug","problem_url","url"):
                name=v.removeprefix("lefttosolve:").split("/p/")[-1].removeprefix("proofs/").removeprefix("reductions/").removesuffix(".lean")
                root=root_of(name)
                if root:yield (root,k,name)
            if isinstance(v,(dict,list)):yield from claim_values(v,k)
    elif isinstance(value,list):
        for datum in value:yield from claim_values(datum,parent)

with TemporaryDirectory() as tmp:
    top=Path(tmp)
    up=top/"canonical.git"
    canonical_ref=remote_head_objects(up,remote_up,{"main":None},"blob:none")
    upstream=canonical_ref["main"]
    uts,utables=source_roots(up,remote_up,canonical_ref)
    canonical=utables[uts["main"]]
    for path,(root,oid) in canonical.items():result[root]["canonical"][path]=oid
    fk=top/"fork.git"
    forkheads=remote_head_objects(fk,remote_fork,list_refs(remote_fork,"*"),"blob:none")
    fts,ftables=source_roots(fk,remote_fork,forkheads)
    for branch,t in fts.items():
        for path,(family,oid) in ftables[t].items():
            previous=canonical.get(path)
            if previous and previous[1]==oid:continue
            row=result[family]["fork_changes"].setdefault(path,[])
            row.append({"branch":branch,"head":forkheads[branch],"blob":oid,"canonical_blob":previous[1] if previous else None})
    math=top/"workers.git"
    workers=remote_head_objects(math,remote_math,list_refs(remote_math,"research/math-fleet/w*"),"blob:none")
    current={b:commit_tree(math,h) for b,h in workers.items()}
    @lru_cache(maxsize=None)
    def listing(oid):return entries(math,oid)
    for name in ("research","math-fleet","workers"):
        load_objects(math,remote_math,current.values())
        current={b:listing(oid)[name][1] for b,oid in current.items() if name in listing(oid)}
    load_objects(math,remote_math,current.values())
    subtrees={}
    for b,oid in current.items():
        match=re.match(r"(w\d+)",b.rsplit("/",1)[-1])
        if match and match[1] in listing(oid):subtrees[b]=listing(oid)[match[1]][1]
    # The initial blobless fetch includes every reachable directory tree.
    load_objects(math,remote_math,subtrees.values())
    found=defaultdict(list)
    for b,t in subtrees.items():
        for line in git(math,"ls-tree","-r",t).splitlines():
            h,path=line.split(b"\t",1)
            name=path.decode()
            base=Path(name).name.lower()
            if not re.search(r"(claim|lease|^state[.-]|^active[.-]|^assignment)",base):continue
            if not base.endswith((".json",".jsonl",".md",".txt",".tsv",".yaml",".yml")):continue
            oid=h.split()[2].decode()
            found[oid].append([b,name])
    load_objects(math,remote_math,found,"blob")
    for offset in range(0,len(found),70):
        ids=sorted(found)[offset:offset+70]
        for oid,data in read_blobs(math,ids):
            text=data.decode(errors="replace")
            if not any(key in text for key in roots):continue
            parsed=[]
            try:parsed=list(claim_values(json.loads(text)))
            except ValueError:
                for line in text.splitlines():
                    if not re.search(r"(claim|target|problem|lease|worker)",line,re.I):continue
                    for key in roots:
                        if key in line:parsed.append((key,"unstructured mention",line.strip()[:230]))
            for family,field,value in sorted(set(parsed)):
                result[family]["worker_records"].append({"blob":oid,"field":field,"value":value,"locations":found[oid]})
    record={"time":datetime.now(timezone.utc).isoformat(),"canonical_head":upstream,"worker_heads":workers,"worker_directories_read":len(subtrees),"claim_files":sum(map(len,found.values())),"claim_blobs":len(found),"fork_heads":forkheads,"cash_roots":result,"scope":"All 64 advertised cash-root IDs. Fork differences are physical path differences between each tip and the pinned canonical main. Worker records are evidence for ownership review, not automatic proof of a live claim. Compare contemporary PR paths, current signed filings, public live agents and both guards before staking any target."}
    output_path.parent.mkdir(parents=True,exist_ok=True)
    output_path.write_text(json.dumps(record,indent=2,sort_keys=True)+"\n")
    summary={k:{"physical_root_proof":v["canonical"].get("proofs/"+k+".lean"),"canonical_family_files":len(v["canonical"]),"distinct_fork_paths":len(v["fork_changes"]),"worker_records":len(v["worker_records"])} for k,v in result.items()}
    print("CASH_SCOPE "+json.dumps({"upstream":upstream,"workers":len(workers),"forks":len(forkheads),"summary":summary}),flush=True)

    from importlib.util import module_from_spec,spec_from_file_location
    spec=spec_from_file_location("authored_pull_requests",roster_path.parent/"authored-pr-heads.py")
    audit=module_from_spec(spec);spec.loader.exec_module(audit)
    prior=audit.compare_open_prs(up,fk,remote_up,remote_fork,uts["main"],forkheads,fts,(git,entries,load_objects,commit_tree))
    prior["canonical_main"]=upstream
    (output_path.parent/"authored-open-prs.json").write_text(json.dumps(prior,indent=2,sort_keys=True)+"\n")
    same={n:[p for p,q in entry["files"].items() if q["identical"]] for n,entry in prior["rows"].items()}
    conflicts=[n for n,entry in prior["rows"].items() if entry["mergeable"]=="CONFLICTING"]
    print("AUTHORED_PR_RECONCILIATION "+json.dumps({"count":prior["open_count"],"already_on_main":{n:p for n,p in same.items() if p},"conflicts":conflicts,"canonical":upstream}),flush=True)
