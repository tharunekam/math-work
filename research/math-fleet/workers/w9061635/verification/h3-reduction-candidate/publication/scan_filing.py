"""Compare each fleet claim and each submission branch to the live Wilson tree using public Git objects."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import datetime
import json
import re
import subprocess
import gzip
import os
import urllib.request


root=Path.cwd()
out=root/"audit-results"
out.mkdir(exist_ok=True)
prefix="oeis-a059958"
h3=prefix+".R1.H2.R1.H3"
h1=prefix+".R1.H2.R1.H1"
def git(cwd,*args,strict=True,data=None):
    p=subprocess.run(["git",*args],cwd=cwd,input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    if strict and p.returncode: raise RuntimeError(str(args)+" "+p.stderr.decode(errors="replace")[-1800:])
    return p.stdout
def lines(data):
    return data.decode(errors="replace").splitlines()
def bare(name,repo,refspecs,filtertype):
    directory=root/name
    directory.mkdir()
    git(directory,"init","--bare","-q")
    git(directory,"remote","add","origin",f"https://github.com/{repo}.git")
    git(directory,"-c","protocol.version=2","fetch","-q","--no-tags","--depth=1","--filter="+filtertype,"origin",*refspecs)
    return directory
def getrefs(d):
    return {r.split(" ",1)[1]:r.split(" ",1)[0] for r in lines(git(d,"for-each-ref","--format=%(objectname) %(refname:strip=2)","refs/heads"))}
def listing(d,sha,paths=None,recursive=False):
    args=["ls-tree"]
    if recursive:args.append("-r")
    args.extend([sha,"--",*(paths or [])])
    rows=[]
    for line in lines(git(d,*args)):
        meta,path=line.split("\t",1)
        mode,kind,oid=meta.split()
        rows.append((kind,oid,path))
    return rows
def fleet():
    d=bare("math-work","tharunekam/math-work",["+refs/heads/research/math-fleet/w*:refs/heads/research/math-fleet/w*","+refs/heads/main:refs/heads/main"],"blob:limit=18000")
    refs=getrefs(d)
    objrefs={}
    perref={}
    for ref,sha in refs.items():
        worker=ref.rsplit("/",1)[-1]
        short=re.match(r"w\d+",worker)
        roots=["research/math-fleet/claims","research/math-fleet/CLAIMS.md","research/math-fleet/CLAIMS.jsonl","research/math-fleet/registry"]
        if short:
            for name in {worker,short[0]}:roots.append("research/math-fleet/workers/"+name)
        else: roots.append("research/math-fleet/workers")
        records=[]
        for kind,oid,path in listing(d,sha,roots,True):
            if kind!="blob":continue
            basename=path.rsplit("/",1)[-1].lower()
            top=path.split("/workers/")[-1].split("/")
            claim=("claim" in basename or "lease" in basename) and not any(p in {"verification","snapshots","archive","runs","logs","receipts"} for p in top[1:-1])
            central=path.startswith(("research/math-fleet/claims/","research/math-fleet/registry/","research/math-fleet/CLAIMS"))
            ownstate=len(top)<=2 and basename in {"status.json","worker.json","claim.md","claim.json","status.md"}
            if not(claim or central or ownstate): continue
            objrefs.setdefault(oid,[]).append([ref,path])
            records.append([path,oid])
        perref[ref]={"head":sha,"records":records}
    blobs=list(objrefs)
    data=git(d,"cat-file","--batch",data=("\n".join(blobs)+"\n").encode())
    off=0;hits=[];failed=[]
    for oid in blobs:
        sep=data.index(b"\n",off);header=data[off:sep].decode().split()
        if len(header)!=3:failed.append([oid,header]);off=sep+1;continue
        actual,kind,size=header;assert actual==oid and kind=="blob"
        start=sep+1;end=start+int(size);buf=data[start:end].decode(errors="replace");off=end+1
        if prefix in buf.lower():
            ls=buf.splitlines()
            positions=[i for i,l in enumerate(ls) if prefix in l.lower()]
            snippets=["\n".join(ls[max(0,i-2):min(len(ls),i+3)])[:1100] for i in positions[:20]]
            hits.append({"git_blob":oid,"refs":objrefs[oid],"contains_exact_h3":h3.lower() in buf.lower(),"context":snippets})
    payload={"refs":perref,"total_refs":len(refs),"unique_claim_objects":len(blobs),"missing":failed,"related_claims":hits}
    (out/"worker-claims.json").write_text(json.dumps(payload,indent=2)+"\n")
    print("WORKER AUDIT",len(refs),len(blobs),len(failed),[(q["contains_exact_h3"],q["refs"][:1],q["context"][:1]) for q in hits],flush=True)
    assert not failed
def forks():
    d=bare("submission-fork","tharunekam/open-math-agents",["+refs/heads/*:refs/heads/*"],"blob:none")
    refs=getrefs(d);cache={};perref={};totals={}
    for ref,sha in refs.items():
        matched={}
        for kind,tree,dir_name in listing(d,sha,["proofs","reductions","statements"]):
            if kind!="tree":continue
            key=(tree,dir_name)
            if key not in cache:
                cache[key]={path:oid for kind,oid,path in listing(d,tree) if kind=="blob" and path.startswith(prefix)}
            for p,oid in cache[key].items():matched[dir_name+"/"+p]=oid
        perref[ref]={"head":sha,"matches":matched}
        for path,oid in matched.items():totals.setdefault(path,{}).setdefault(oid,[]).append(ref)
    payload={"total_refs":len(refs),"cached_directory_trees":len(cache),"paths":totals,"refs":perref}
    (out/"fork-branches.json").write_text(json.dumps(payload,indent=2)+"\n")
    print("FORK AUDIT",len(refs),len(cache),[(p,{oid:len(rr) for oid,rr in vals.items()}) for p,vals in totals.items()],flush=True)
    assert refs and "main" in refs

def api(path):
    request=urllib.request.Request("https://api.github.com/repos/lefttosolve2/open-math-agents/"+path,
        headers={"Accept":"application/vnd.github+json","Authorization":"Bearer "+os.environ["GH_TOKEN"],
                 "User-Agent":"Wilson-H3-exact-filing-audit"})
    with urllib.request.urlopen(request,timeout=90) as response:
        raw=response.read()
    return json.loads(raw),raw

def batch_objects(directory,identifiers,chunk=24):
    unique=list(dict.fromkeys(identifiers))
    for start in range(0,len(unique),chunk):
        requested=unique[start:start+chunk]
        data=git(directory,"cat-file","--batch",data=("\n".join(requested)+"\n").encode())
        offset=0
        for expected in requested:
            separator=data.index(b"\n",offset)
            header=data[offset:separator].decode().split()
            if len(header)!=3:raise RuntimeError("Missing git object "+str(header))
            actual,kind,size=header
            assert actual==expected
            begin=separator+1;end=begin+int(size)
            yield actual,kind,data[begin:end]
            assert data[end:end+1]==b"\n"
            offset=end+1
        assert offset==len(data)

def tree_entries(data):
    offset=0
    while offset<len(data):
        separator=data.index(b" ",offset)
        end=data.index(b"\0",separator+1)
        mode=data[offset:separator].decode("ascii")
        name=data[separator+1:end].decode("utf-8")
        identifier=data[end+1:end+21].hex()
        assert len(identifier)==40
        yield mode,name,identifier
        offset=end+21
    assert offset==len(data)

def upstream_open_files():
    all_pulls={};passes=[]
    for attempt in range(2):
        seen=set();page=1
        while True:
            rows,raw=api("pulls?state=open&sort=created&direction=asc&per_page=100&page="+str(page))
            assert isinstance(rows,list)
            (out/("upstream-open-pass-"+str(attempt+1)+"-page-"+str(page)+".json.gz")).write_bytes(gzip.compress(raw,mtime=0))
            for row in rows:
                number=row["number"];seen.add(number)
                all_pulls[number]={"number":number,"url":row["html_url"],"head":row["head"]["sha"],
                    "head_ref":row["head"]["ref"],"title":row["title"],"updated_at":row["updated_at"]}
            print("UPSTREAM METADATA",attempt+1,page,len(rows),len(all_pulls),flush=True)
            if len(rows)<100:break
            page+=1
        passes.append({"pass":attempt+1,"pages":page,"open_count":len(seen),"numbers":sorted(seen)})
    directory=root/"upstream-open"
    directory.mkdir()
    git(directory,"init","--bare","-q")
    git(directory,"remote","add","origin","https://github.com/lefttosolve2/open-math-agents.git")
    specs=["+refs/heads/main:refs/heads/main"]+[
        "+refs/pull/"+str(number)+"/head:refs/heads/pr-"+str(number) for number in sorted(all_pulls)]
    git(directory,"-c","protocol.version=2","fetch","-q","--no-tags","--depth=1","--filter=blob:none",
        "--stdin","origin",data=("\n".join(specs)+"\n").encode())
    refs=getrefs(directory)
    assert len(refs)==len(all_pulls)+1 and "main" in refs
    commit_trees={}
    for oid,kind,data in batch_objects(directory,refs.values(),128):
        assert kind=="commit"
        first=data.split(b"\n",1)[0].decode("ascii")
        assert first.startswith("tree ")
        commit_trees[oid]=first[5:]
    roots={}
    for oid,kind,data in batch_objects(directory,commit_trees.values(),64):
        assert kind=="tree"
        roots[oid]={name:tree for mode,name,tree in tree_entries(data)
            if mode=="40000" and name in {"proofs","reductions"}}
    needed=[tree for entries in roots.values() for tree in entries.values()]
    matches={}
    marker=(" "+h3).encode("ascii")
    for oid,kind,data in batch_objects(directory,needed):
        assert kind=="tree"
        matches[oid]=({name:blob for mode,name,blob in tree_entries(data)
            if name.startswith(h3)} if marker in data else {})
    results={};head_changes=[]
    for ref,head in refs.items():
        files={}
        for directory_name,tree in roots[commit_trees[head]].items():
            files.update({directory_name+"/"+name:blob for name,blob in matches[tree].items()})
        number=None if ref=="main" else int(ref.removeprefix("pr-"))
        if number is not None and all_pulls[number]["head"]!=head:
            head_changes.append({"number":number,"metadata_head":all_pulls[number]["head"],"fetched_head":head})
        results[ref]={"head":head,"root_tree":commit_trees[head],"exact_H3_family_files":files}
    payload={"observed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "metadata_passes":passes,"open_PR_union_count":len(all_pulls),"git_ref_count":len(refs),
        "distinct_commit_trees":len(roots),"distinct_proof_reduction_trees":len(matches),
        "metadata_head_changes":head_changes,"pull_requests":all_pulls,"refs":results,
        "scope":"Every exact H3-family proof/reduction path on the fetched current main and the union of every open PR from two full metadata passes."}
    (out/"upstream-open-H3-files.json").write_text(json.dumps(payload,indent=2)+"\n",encoding="utf-8")
    hits={ref:row["exact_H3_family_files"] for ref,row in results.items() if row["exact_H3_family_files"]}
    print("UPSTREAM EXACT H3 FILE AUDIT",len(all_pulls),len(refs),len(matches),json.dumps(hits),flush=True)

with ThreadPoolExecutor(max_workers=2) as pool:
    for future in [pool.submit(fleet),pool.submit(forks)]:future.result()
(out/"worker-and-fork-completed-at.txt").write_text(datetime.datetime.now(datetime.timezone.utc).isoformat()+"\n")
upstream_open_files()
(out/"completed-at.txt").write_text(datetime.datetime.now(datetime.timezone.utc).isoformat()+"\n")
