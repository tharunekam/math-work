"""Compare each fleet claim and each submission branch to the live Wilson tree using public Git objects."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import datetime
import json
import re
import subprocess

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
            hits.append({"git_blob":oid,"refs":objrefs[oid],"contains_exact_h3":h3 in buf.lower(),"context":snippets})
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
with ThreadPoolExecutor(max_workers=2) as pool:
    for f in [pool.submit(fleet),pool.submit(forks)]:f.result()
(out/"completed-at.txt").write_text(datetime.datetime.now(datetime.timezone.utc).isoformat()+"\n")
