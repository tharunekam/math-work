"""Check current signed filings and live fleet/fork holdings for both general BSD names."""
import concurrent.futures
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

TARGETS = ("wp-birch-and-swinnerton-dyer-conjecture", "WeierstrassCurve.Affine.NumberField.strongBSD")
OUT = Path("alias-evidence")
OUT.mkdir(exist_ok=True)


def dump(name, data):
    (OUT/name).write_text(json.dumps(data, ensure_ascii=False, separators=(",",":"))+"\n")


def http(url, as_json=True):
    for attempt in range(4):
        try:
            req=urllib.request.Request(url,headers={"User-Agent":"math-fleet-eligibility-audit"})
            with urllib.request.urlopen(req,timeout=50) as r: raw=r.read()
            return json.loads(raw) if as_json else raw.decode()
        except Exception:
            if attempt==3: raise
            time.sleep(2**attempt)


def site():
    base="https://lefttosolve.com/api/"
    def page(start,n):
        d=http(base+"receipts?"+urllib.parse.urlencode(dict(after=start,limit=n)));return d
    sample=page(0,1);top=sample["head"]["seq"]
    def inspect(start):
        n=min(500,top-start);d=page(start,n)
        rows=d["receipts"]
        ids=[r["seq"]for r in rows]
        if ids!=list(range(start+1,start+n+1)):raise ValueError(("noncontiguous receipt page",start,len(ids)))
        matches=[r for r in rows if any(t in json.dumps(r) for t in TARGETS)]
        return {"start":start+1,"through":start+n,"matches":matches}
    with concurrent.futures.ThreadPoolExecutor(4)as ex:census=list(ex.map(inspect,range(0,top,500)))
    paths=[kind+"/"+t+extra+".lean"for t in TARGETS for kind,extra in (("proofs",""),("reductions",".R1"),("reductions",".R2"))]
    args=dict(view="earliest",paths=",".join(paths))
    queue=http(base+"queue?"+urllib.parse.urlencode(args))
    pending=http(base+"pending?"+urllib.parse.urlencode({**args,"by":"math-fleet-eligibility-audit"}))
    result={"through":top,"pages":census,"pending":pending,"queue":queue,"profiles":{}}
    for name in TARGETS:
        brief=http("https://lefttosolve.com/p/"+name+"/agent.txt",False)
        (OUT/("agent-"+name+".txt")).write_text(brief)
        card=http(base+"problems/"+name)
        result["profiles"][name]={k:v for k,v in card.items()if k!="statement"}
    dump("signed.json",result)
    print("signed through",top,"matches",[(r["seq"],r.get("path"))for p in census for r in p["matches"]],flush=True)


def git(args,repo=None,stdin=None):
    cmd=["git","-c","pack.threads=1","-c","core.deltaBaseCacheLimit=32m"]
    if repo:cmd+=["-C",str(repo)]
    return subprocess.check_output(cmd+list(args),input=stdin,timeout=300)


def checkout(owner,repository,select):
    url=f"https://github.com/{owner}/{repository}.git"
    refs={}
    for line in git(["ls-remote","--refs",url,"refs/heads/*"]).decode().splitlines():
        sha,ref=line.split()
        if select(ref):refs[ref]=sha
    repo=Path(tempfile.mkdtemp(prefix="bsd-alias-"))
    git(["init","--bare","-q",str(repo)])
    git(["remote","add","origin",url],repo)
    git(["config","remote.origin.promisor","true"],repo)
    git(["config","remote.origin.partialclonefilter","blob:none"],repo)
    sources="".join(f"+{r}:refs/check/{r[11:]}\n"for r in refs)
    git(["fetch","-q","--no-tags","--depth=1","--filter=blob:none","--stdin","origin"],repo,sources.encode())
    verified={}
    for ref in refs:
        oid=git(["rev-parse","refs/check/"+ref[11:]],repo).decode().strip()
        if oid!=refs[ref]:raise RuntimeError(("moving head",ref,refs[ref],oid))
        verified[ref]=oid
    return repo,verified


def blobs(repo,oids):
    if not oids:return
    git(["fetch","-q","--no-tags","--no-write-fetch-head","--filter=tree:0","--stdin","origin"],repo,("\n".join(oids)+"\n").encode())
    env={**os.environ,"GIT_NO_LAZY_FETCH":"1"}
    with subprocess.Popen(["git","-C",str(repo),"-c","core.deltaBaseCacheLimit=24m","cat-file","--batch"],env=env,stdin=subprocess.PIPE,stdout=subprocess.PIPE)as proc:
        for oid in oids:
            proc.stdin.write(oid.encode()+b"\n");proc.stdin.flush()
            fields=proc.stdout.readline().split()
            if len(fields)!=3 or fields[0].decode()!=oid: raise RuntimeError(("unavailable object",oid,fields))
            typ,size=fields[1:];raw=proc.stdout.read(int(size))
            if proc.stdout.read(1)!=b"\n" or hashlib.sha1(typ+b" "+size+b"\0"+raw).hexdigest()!=oid:raise ValueError(("invalid object",oid))
            yield oid,raw
        proc.stdin.close()


def ownership():
    repo,refs=checkout("tharunekam","math-work",lambda r: True)
    print("math-work heads",len(refs),flush=True)
    paths={}
    for ref,sha in refs.items():
        branch=ref.split("refs/heads/",1)[1]
        worker=re.fullmatch(r"research/math-fleet/(w\d+)",branch)
        if worker:
            base="research/math-fleet/workers/"+worker[1]+"/"
            wanted=[base+"CLAIM.json",base+"STATE.json"]
        elif "coord" in branch or "operations" in branch or branch=="main":
            wanted=["research/math-fleet"]
        else:
            # Each branch is also checked for direct mentions in its own ref name.
            continue
        entries=git(["ls-tree","-r",sha,"--",*wanted],repo).decode().splitlines()
        for entry in entries:
            head,path=entry.split("\t",1);mode,typ,oid=head.split()
            b=path.rsplit("/",1)[-1].lower()
            if typ!="blob" or not (b in ("claim.json","state.json","registry.json","claims.json","coordination.json","operations.json") or "registry" in b and b.endswith(".json")):continue
            paths.setdefault(oid,[]).append([ref,path])
    hits=[]
    for oid,raw in blobs(repo,sorted(paths)):
        s=raw.decode(errors="replace")
        for t in TARGETS:
            for m in re.finditer(re.escape(t),s):
                hits.append([t,oid,paths[oid],s[max(0,m.start()-140):m.end()+180]])
    dump("fleet.json",{"refs":refs,"files":paths,"matches":hits,
         "ref_name_matches":[r for r in refs if any(t.lower() in r.lower()for t in TARGETS)]})
    print("fleet objects",len(paths),"mentions",len(hits),flush=True)


def fork():
    out={}
    for owner in ["lefttosolve2","tharunekam"]:
        repo,refs=checkout(owner,"open-math-agents",lambda r:owner!="lefttosolve2" or r=="refs/heads/main")
        oids={}
        for ref,sha in refs.items():
            lines=git(["ls-tree",sha,"--","proofs","reductions"],repo).decode().splitlines()
            for l in lines:
                hdr,k=l.split("\t",1);mode,typ,oid=hdr.split()
                if typ=="tree":oids.setdefault(oid,[]).append([ref,k])
        hits={}
        for oid,raw in blobs(repo,sorted(oids)):
            if not any(b" "+t.encode()+b"." in raw for t in TARGETS):continue
            rows=[];i=0
            while i<len(raw):
                j=raw.index(b" ",i);k=raw.index(b"\0",j+1);name=raw[j+1:k].decode(errors="replace")
                if any(name.startswith(t+".") for t in TARGETS):rows.append([name,raw[k+1:k+21].hex()])
                i=k+21
            if rows:hits[oid]=rows
        out[owner]={"refs":refs,"dirs":oids,"matches":hits}
        print("holdings",owner,"heads",len(refs),"dirs",len(oids),"hits",hits,flush=True)
    dump("holdings.json",out)


if __name__=="__main__":
    import sys
    {"site":site,"ownership":ownership,"fork":fork}[sys.argv[1]]()
