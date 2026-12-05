"""Read every open upstream PR and one day of merges, then inspect immutable Git objects for the prize target."""
from collections import defaultdict
from datetime import datetime, timedelta, timezone
from hashlib import sha1, sha256
from pathlib import Path
import gzip
import json
import os
import re
import subprocess
import sys
import tempfile
import time

REPO="lefttosolve2/open-math-agents"
TARGET="Erdos601.erdos_601"
OUT=Path("prize-601-evidence")
OUT.mkdir(exist_ok=True)
GIT=["git","-c","protocol.version=2","-c","pack.threads=1","-c","core.deltaBaseCacheLimit=32m","-c","fetch.negotiationAlgorithm=noop"]
ENV={**os.environ,"GIT_NO_LAZY_FETCH":"1"}
OID=re.compile(r"[0-9a-f]{40}")
def now():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
def save(name,data):
    (OUT/name).write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
def query(variables):
    doc="""query($cursor:String,$state:PullRequestState!,$order:IssueOrderField!,$n:Int!){
      repository(owner:"lefttosolve2",name:"open-math-agents"){
        pullRequests(first:$n,after:$cursor,baseRefName:"main",states:[$state],orderBy:{field:$order,direction:DESC}){
          nodes{number title headRefName headRefOid baseRefOid updatedAt mergedAt}
          pageInfo{hasNextPage endCursor}
        }
      }
    }"""
    for n in (100,100,50,30,10):
        p=subprocess.run(["gh","api","graphql","--input","-"],input=json.dumps({"query":doc,"variables":dict(variables,n=n)}),text=True,capture_output=True,timeout=110)
        if p.returncode==0:
            o=json.loads(p.stdout)
            if not o.get("errors") and o.get("data",{}).get("repository"):
                return o["data"]["repository"]["pullRequests"]
        if "rate limit" in p.stderr.lower():
            raise RuntimeError("GitHub reported a rate limit during the full roster")
        time.sleep(1)
    raise RuntimeError("Could not read the complete metadata page at "+str(variables))
def roster():
    start=now()
    recent=(datetime.now(timezone.utc)-timedelta(hours=24)).strftime("%Y-%m-%dT%H:%M:%SZ")
    rows={};reports={}
    for state,order,cut in (("OPEN","CREATED_AT",None),("MERGED","UPDATED_AT",recent),("OPEN","UPDATED_AT",start)):
        cursor=None;pages=0;seen=set();nmatched=0
        while True:
            page=query(dict(cursor=cursor,state=state,order=order))
            pages+=1
            for row in page["nodes"]:
                if not OID.fullmatch(row["headRefOid"]) or not OID.fullmatch(row["baseRefOid"]):
                    raise ValueError(("incomplete PR identity",row))
                if cut and row["updatedAt"]<cut:continue
                if state=="MERGED" and (not row["mergedAt"] or row["mergedAt"]<recent):continue
                rows[row["number"]]=dict(row,state=state);nmatched+=1
            if pages%40==0:print("ROSTER",state,order,pages,nmatched,flush=True)
            pi=page["pageInfo"]
            if not pi["hasNextPage"] or cut and any(p["updatedAt"]<cut for p in page["nodes"]):break
            cursor=pi["endCursor"]
            if not cursor or cursor in seen:raise ValueError("invalid cursor")
            seen.add(cursor)
        reports[state+"_"+order]={"pages":pages,"observed":nmatched}
    ordered=[rows[n] for n in sorted(rows)]
    raw="".join(json.dumps(row,separators=(",",":"))+"\n" for row in ordered).encode()
    (OUT/"roster.jsonl.gz").write_bytes(gzip.compress(raw,mtime=0))
    info={"target":TARGET,"repo":REPO,"start":start,"finished":now(),"merged_since":recent,"distinct_prs":len(ordered),"distinct_heads":len({r["headRefOid"] for r in ordered}),"roster_raw_sha256":sha256(raw).hexdigest(),"passes":reports,"metadata_matches":[r for r in ordered if re.search(r"(erd[oő]s[ ._–-]*601|erdos_601|HasPathOrIndepSetOfType)",r["title"]+" "+r["headRefName"],re.I)]}
    save("roster.json",info)
    print("PR601_ROSTER",json.dumps(info),flush=True)
def entries(data):
    i=0
    while i<len(data):
        sep=data.index(b" ",i);end=data.index(b"\0",sep+1)
        if end+21>len(data):raise ValueError("truncated Git tree")
        yield data[i:sep],data[sep+1:end],data[end+1:end+21].hex()
        i=end+21
def read_group(kind,ids,repo):
    def run(cmd,**kwargs):
        return subprocess.run(cmd,cwd=repo,env=ENV,capture_output=True,timeout=280,**kwargs)
    raw=("\n".join(ids)+"\n").encode()
    args=GIT+["fetch","-q","--depth=1","--no-tags","--no-write-fetch-head","--no-auto-maintenance","--recurse-submodules=no","--filter=tree:0","--stdin","https://github.com/"+REPO+".git"]
    fetched=run(args,input=raw)
    found={}
    with subprocess.Popen(GIT+["cat-file","--batch"],cwd=repo,env=ENV,stdin=subprocess.PIPE,stdout=subprocess.PIPE) as p:
        for ident in ids:
            p.stdin.write((ident+"\n").encode());p.stdin.flush()
            header=p.stdout.readline().split()
            if header==[ident.encode(),b"missing"]:continue
            want=b"commit" if kind=="commits" else b"tree"
            if len(header)!=3 or header[:2]!=[ident.encode(),want]:raise ValueError(("unexpected object",kind,header))
            size=header[2];data=p.stdout.read(int(size))
            if len(data)!=int(size) or p.stdout.read(1)!=b"\n" or sha1(want+b" "+size+b"\0"+data).hexdigest()!=ident:raise ValueError("Invalid native Git object")
            if kind=="commits":
                line=data.split(b"\n",1)[0].decode()
                if not line.startswith("tree ") or not OID.fullmatch(line[5:]):raise ValueError("invalid root")
                found[ident]=line[5:]
            elif kind=="roots":
                found[ident]={name.decode():[mode.decode(),oid] for mode,name,oid in entries(data) if name in (b"proofs",b"reductions",b"statements")}
            else:
                tag=TARGET.encode()+b"."
                direct={tag+b"lean",tag+b"disproof.lean"}
                needle=tag+b"R"
                present=b" "+needle in data or any(b" "+n+b"\0" in data for n in direct)
                found[ident]=[[name.decode(),mode.decode(),oid] for mode,name,oid in entries(data) if name in direct or name.startswith(needle) and name.endswith(b".lean")] if present else []
        p.stdin.close()
    return found
def scan(kind,objects,width=240):
    result={};todo=sorted(set(objects))
    for i in range(0,len(todo),width):
        group=todo[i:i+width]
        with tempfile.TemporaryDirectory() as repo:
            subprocess.run(["git","init","--bare","-q",repo],check=True)
            for key,val in (("remote.origin.promisor","true"),("remote.origin.partialclonefilter","tree:0")):
                subprocess.run(["git","-C",repo,"config",key,val],check=True)
            for attempt in range(3):
                gap=sorted(set(group)-result.keys())
                if not gap:break
                chunk=max(1,(len(gap)+(1<<attempt)-1)//(1<<attempt))
                for j in range(0,len(gap),chunk):result.update(read_group(kind,gap[j:j+chunk],repo))
        if (i//width)%8==0 or i+width>=len(todo):
            print("NATIVE",kind,min(i+width,len(todo)),len(todo),"verified",len(result),flush=True)
            (OUT/(kind+".json.gz")).write_bytes(gzip.compress(json.dumps(result,separators=(",",":")).encode(),mtime=0))
    return result,sorted(set(todo)-result.keys())
def physical():
    initial=Path("roster")
    info=json.loads((initial/"roster.json").read_bytes())
    data=gzip.decompress((initial/"roster.jsonl.gz").read_bytes())
    assert sha256(data).hexdigest()==info["roster_raw_sha256"]
    rows=[json.loads(l) for l in data.splitlines()]
    shard=int(os.environ["SHARD"]);groups=int(os.environ["GROUPS_TOTAL"])
    current=[r for r in rows if int(r["headRefOid"][:8],16)%groups==shard]
    heads={r["headRefOid"] for r in current}
    commits,missing_heads=scan("commits",heads,320)
    roots,missing_roots=scan("roots",commits.values(),320)
    bad=[(root,d,typ,obj) for root,dirs in roots.items() for d,(typ,obj) in dirs.items() if typ!="40000"]
    directories,missing_dirs=scan("directories",[oid for dirs in roots.values() for mode,oid in dirs.values() if mode=="40000"],192)
    hits=[]
    for row in current:
        root=commits.get(row["headRefOid"])
        for kind,(mode,oid) in roots.get(root,{}).items():
            for name,entry,ident in directories.get(oid,[]):
                hits.append({"number":row["number"],"head":row["headRefOid"],"base":row["baseRefOid"],"root":root,"directory":oid,"path":kind+"/"+name,"mode":entry,"oid":ident})
    complete=not (missing_heads or missing_roots or missing_dirs or bad)
    result={"target":TARGET,"shard":shard,"groups":groups,"roster_sha256":info["roster_raw_sha256"],"prs":len(current),"heads":len(heads),"verified_commits":len(commits),"roots":len(roots),"directory_trees":len(directories),"missing_heads":missing_heads,"missing_roots":missing_roots,"missing_directories":missing_dirs,"non_directory_entries":bad,"physical_matches":hits,"all_verified":complete,"finished":now()}
    save("result.json",result)
    print("PR601_PHYSICAL",json.dumps(result),flush=True)
    if not complete:raise RuntimeError("Some immutable objects still require verification")
if __name__=="__main__":
    {"roster":roster,"physical":physical}[sys.argv[1]]()
