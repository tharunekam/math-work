#!/usr/bin/env python3
"""Inventory live Git heads and prospective Erdős 203 claims without changing remote refs."""
import collections
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

root_problem = "Erdos203.erdos_203"
owner = re.compile(r"(?:^|[/_.-])(w\d+)(?=$|[/_.-])", re.I)
problem = re.compile(r"\berd[oő]s[\s./_#-]*203\b|\berdos_203\b|(?:problem(?:_id)?|erdos_id)\W+203\b", re.I)
formula = re.compile(r"2\s*(?:\^|\*\*|pow)\s*[{(]?\s*[a-z0-9_]+.{0,90}?3\s*(?:\^|\*\*|pow)\s*[{(]?\s*[a-z0-9_]+", re.I|re.S)
sierp = re.compile(r"(?:two[- ](?:base|exponent|dimensional)|double|hybrid).{0,45}sierpi[nń]ski|sierpi[nń]ski.{0,80}(?:two[- ](?:base|exponent)|powers of (?:both )?2 and 3)", re.I|re.S)
meta = re.compile(r"(?:^|[._-])(?:claims?|state|status|progress|current|assignment|register|registry|tracking|handoff|worker|ledger|control)(?:$|[._-])", re.I)
extensions = {".md",".txt",".json",".jsonl",".yaml",".yml",".tsv",".csv",".lean",".py",".sh",".mjs",".toml"}
ignore = re.compile(r"(?:^|/)(?:\.git|\.lake|node_modules|vendor)(?:/|$)")
env = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1")

def git(repo, *args, data=None):
    return subprocess.run(["git","-C",str(repo),*args],input=data,stdout=subprocess.PIPE,env=env,check=True).stdout

def snapshot(tmp, name, remote, spec):
    repo = tmp/name
    repo.mkdir()
    git(repo,"init","--bare","-q")
    git(repo,"remote","add","origin","https://github.com/"+remote+".git")
    git(repo,"config","remote.origin.promisor","true")
    git(repo,"config","remote.origin.partialclonefilter","blob:none")
    git(repo,"fetch","-q","--no-tags","--depth=1","--filter=blob:none","origin",spec)
    entries = git(repo,"for-each-ref","--format=%(refname:strip=2) %(objectname)","refs/snapshot")
    return repo, dict(row.rsplit(" ",1) for row in entries.decode().splitlines())

def tree(repo, head, *paths):
    records = git(repo,"ls-tree","-r","-z","--full-tree",head,"--",*paths)
    for row in records.split(b"\0"):
        if row:
            kind, path = row.split(b"\t",1)
            _, typ, sha = kind.split()
            if typ == b"blob":
                yield path.decode("utf-8","replace"), sha.decode()

def read_many(repo, ids):
    ids = sorted(set(ids))
    for i in range(0,len(ids),256):
        batch = ids[i:i+256]
        want = ("\n".join(batch)+"\n").encode()
        git(repo,"-c","fetch.negotiationAlgorithm=noop","fetch","-q","--no-tags","--no-write-fetch-head","--recurse-submodules=no","--filter=blob:none","--stdin","origin",data=want)
        raw = git(repo,"cat-file","--batch",data=want)
        pos = 0
        for sha in batch:
            end = raw.index(b"\n",pos)
            hdr = raw[pos:end].split()
            if len(hdr)!=3 or hdr[0].decode()!=sha or hdr[1]!=b"blob":
                raise RuntimeError(("missing object",sha,hdr))
            size = int(hdr[2]); pos = end+1
            yield sha,raw[pos:pos+size].decode("utf-8","replace")
            pos += size+1

def inspect_work(repo, refs):
    evidence = collections.defaultdict(list)
    unresolved, path_hits, workers = [], {}, 0
    for ref,head in refs.items():
        who = owner.search(ref)
        wid = who[1].lower() if who else None
        fleet = bool(re.fullmatch(r"research/math-fleet/w\d+",ref))
        workers += fleet
        count=0
        for path,sha in tree(repo,head):
            if ignore.search(path): continue
            explicit = bool(problem.search(path) or sierp.search(path))
            if explicit: path_hits.setdefault((path,sha),ref)
            if Path(path).suffix.lower() not in extensions: continue
            p = path.lower(); base = p.rsplit("/",1)[-1]
            own = bool(wid and wid in [m[1].lower() for m in owner.finditer(p)])
            bare_meta = "/" not in p and (meta.search(base) or base=="readme.md")
            central = (ref,p) in {("agent-operations","research/agent-operations/control.json"),("math-fleet-control","research/math-fleet/control.json")}
            unscoped_claim = not owner.search(p) and bool(re.match(r"^claims?(?:[._-]|$)",base))
            close_readme = base in {"readme.md","proof.md"} and bool(wid and re.search(r"/"+wid+r"/(?:[^/]+/){0,1}[^/]+$",p))
            named_worker_record = bool(owner.search(base) and any(meta.search(part) for part in p.split("/")[:-1]))
            if explicit or central or unscoped_claim or (wid and bare_meta) or (own and (meta.search(base) or close_readme or named_worker_record)):
                evidence[sha].append([ref,path])
                if own or (wid and bare_meta and base!="readme.md"): count+=1
        if fleet and not count: unresolved.append(ref)
    hits=[]
    for sha,body in read_many(repo,evidence):
        matches=[]
        for label,regex in (("identifier",problem),("two exponents",formula),("two bases",sierp)):
            match=regex.search(body)
            if match:
                matches.append([label," ".join(body[max(0,match.start()-80):match.end()+120].split())])
        if matches:
            locations=evidence[sha]
            hits.append({"sha":sha,"locations":locations[:8],"other_occurrences":max(0,len(locations)-8),"matches":matches})
    return {"remote_heads":len(refs),"worker_prefix_heads":workers,"distinct_claim_or_status_blobs":len(evidence),"worker_heads_without_identifiable_claim_metadata":unresolved,"candidate_paths":[[ref,p,sha] for (p,sha),ref in path_hits.items()],"content_hits_requiring_review":hits}

def inspect_canonical(repo,head):
    out={}
    for folder in ("proofs","reductions","statements"):
        raw=git(repo,"ls-tree","-z",head+":"+folder)
        out[folder]=[r.split(b"\t",1)[1].decode() for r in raw.split(b"\0") if r and re.match(rb"Erdos203[.]erdos_203(?:[.]|$)",r.split(b"\t",1)[1])]
    oid=git(repo,"rev-parse",head+":data/catalog.json").decode().strip()
    _,body=next(read_many(repo,[oid])); catalog=json.loads(body)
    out["formal_conjectures_pin"]=catalog["meta"]["upstreamCommit"]
    out["catalog"]=next(row for row in catalog["problems"] if row["id"]==root_problem)
    return out

def inspect_fork(repo,refs):
    files=["proofs/"+root_problem+t+".lean" for t in ("",".R1.H1",".R2.H1")]
    groups=collections.defaultdict(list)
    for ref,sha in refs.items(): groups[sha].append(ref)
    hits=[]
    for sha,branches in groups.items():
        for path,blob in tree(repo,sha,*files): hits.append([branches,path,blob])
    return {"remote_heads":len(refs),"distinct_heads":len(groups),"direct_or_covering_core_files":hits}

with tempfile.TemporaryDirectory(prefix="erdos203-") as tmp:
    tmp=Path(tmp)
    spec="+refs/heads/*:refs/snapshot/*"
    w,wr=snapshot(tmp,"work","tharunekam/math-work",spec)
    f,fr=snapshot(tmp,"fork","tharunekam/open-math-agents",spec)
    u,ur=snapshot(tmp,"up","lefttosolve2/open-math-agents","+refs/heads/main:refs/snapshot/main")
    result={"upstream_main":ur["main"],"fork_main":fr.get("main"),"canonical":inspect_canonical(u,ur["main"]),"fork":inspect_fork(f,fr),"work":inspect_work(w,wr)}
    print(json.dumps(result,indent=2,ensure_ascii=False))
