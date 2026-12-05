"""Read pinned catalog, git trees and branches, fleet ownership, and public site status. Acquires no lease."""
import concurrent.futures
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time
from urllib.parse import urlencode, quote
from urllib.request import Request,urlopen
from urllib.error import HTTPError

def git(repo,*cmd,check=True):
    p=subprocess.run(["git","-C",str(repo),*cmd],capture_output=True,text=True)
    if check and p.returncode:raise RuntimeError(" ".join(cmd)+" "+p.stderr[:600])
    return p.stdout if p.returncode==0 else None
hub="https://github.com"
root=Path("work");root.mkdir()
fleet=Path("evidence").resolve()
up=root/"up";up.mkdir()
git(up,"init","-q")
git(up,"remote","add","origin",hub+"/lefttosolve2/open-math-agents.git")
git(up,"fetch","--depth=1","--no-tags","--filter=blob:none","origin","refs/heads/main:refs/snapshot/main")
uh=git(up,"rev-parse","refs/snapshot/main").strip()
paths=set(git(up,"ls-tree","-r","--name-only",uh,"proofs","disproofs","reductions","refutations").splitlines())
catalog=json.loads(git(up,"show",uh+":data/catalog.json"))
rows=[p for p in catalog["problems"] if p["kind"]=="open" and p["prize"]]
git(fleet,"fetch","--depth=1","--no-tags","--filter=blob:none","origin",
    "+refs/heads/research/math-fleet/w*:refs/snapshot/workers/w*",
    "+refs/heads/agent-operations:refs/snapshot/operations",
    "+refs/heads/math-fleet-control:refs/snapshot/legacy")
pins={}
def loaded(ref,path):
    h=git(fleet,"rev-parse",ref).strip()
    blob=git(fleet,"rev-parse",ref+":"+path).strip()
    raw=git(fleet,"show",ref+":"+path)
    pins[ref]={"sha":h,"blob":blob}
    return json.loads(raw)
ops=loaded("refs/snapshot/operations","research/agent-operations/CONTROL.json")["tasks"]
legacy=loaded("refs/snapshot/legacy","research/math-fleet/CONTROL.json")["targets"]
keys={k.removeprefix("lefttosolve:") for k in ops if k.startswith("lefttosolve:")}|set(legacy)
protected={p["id"] for p in rows if any(k==p["id"] or k.startswith(p["id"]+".R") for k in keys)}
refs=[(line.split(" ",1)[0],line.split(" ",1)[1]) for line in git(fleet,"for-each-ref","--format=%(refname) %(objectname)","refs/snapshot/workers").splitlines()]
def candidate_ids(obj):
    got=set()
    if isinstance(obj,dict):
        for k in ["problem_id","task","target_id","problem","target","active_problem","current_target","current_task","claimed_target","problemId","task_id","targetId"]:
            val=obj.get(k)
            if isinstance(val,str) and val.startswith("Erdos"):got.add(val)
            elif isinstance(val,dict):got.update(candidate_ids(val))
        for k in ["claim","assignment","current_assignment","task_claim"]: 
            if isinstance(obj.get(k),dict):got.update(candidate_ids(obj[k]))
    return got
worker=[]
for ref,sha in refs:
    slug=ref.split("/")[-1]
    m=re.match(r"(w\d+)",slug)
    if not m:continue
    wid=m[1];directory=f"research/math-fleet/workers/{wid}"
    names=git(fleet,"ls-tree","--name-only",ref+":"+directory,check=False)
    files=[n for n in (names or "").splitlines() if re.fullmatch(r"(?:STATE|CLAIM|ASSIGNMENT|ACTIVE|CURRENT)(?:\.json)",n,re.I)]
    targets=set();states=[];mentioned=set()
    for fn in files:
        raw=git(fleet,"show",ref+":"+directory+"/"+fn,check=False)
        for candidate in rows:
            if candidate["id"] in (raw or ""):mentioned.add(candidate["id"])
        try:row=json.loads(raw);targets.update(candidate_ids(row));states.append(row.get("status") or row.get("phase"))
        except (ValueError,TypeError):pass
    worker.append(dict(branch=slug,head=sha,files=files,targets=sorted(targets),statuses=states,all_text_mentions=sorted(mentioned)))
forkrefs=git(up,"ls-remote","--heads",hub+"/tharunekam/open-math-agents.git")
fork=[line.split("\t")[1].removeprefix("refs/heads/") for line in forkrefs.splitlines()]
def slug(x):return re.sub("[^a-z0-9]","",x.lower())
candidate=[]
exclusions=[]
for p in rows:
    i=p["id"]
    if i in protected:
        exclusions.append(dict(id=i,reason="registry",keys=sorted(k for k in keys if k==i or k.startswith(i+".R"))));continue
    main_paths=[x for x in paths if x in {"proofs/"+i+".lean","disproofs/"+i+".lean","refutations/"+i+".lean"}]
    reductions=sorted(x for x in paths if re.fullmatch("reductions/"+re.escape(i)+r"\.R\d+\.lean",x))
    branches=[w for w in worker if any(n==i or n.startswith(i+".R") for n in w["targets"])]
    related=[k for k in fork if slug(i) in slug(k)]
    if main_paths or branches:
        exclusions.append(dict(id=i,reason="prior proof or owned branch",paths=main_paths,workers=[w["branch"] for w in branches]))
    if not main_paths and not branches:
        candidate.append({"id":i,"prize":p["prize"],"catalog_status":p["erdosState"],"target":p["lean"],
                          "state_text_mentions":[w["branch"] for w in worker if i in w["all_text_mentions"]],"reductions":reductions,"fork_branches":related[:10],"fork_matching_count":len(related),
                          "answer":".answer" in p["lean"],"statement":p["statement"][:360]})
def get(path,args=None):
    base="https://www.lefttosolve.com/api/"
    url=base+path+("?"+urlencode(args) if args else "")
    for n in range(3):
        try:
            with urlopen(Request(url,headers={"User-Agent":"math-fleet-read-only-prize-discovery","Accept":"application/json"}),timeout=20) as f:
                raw=f.read(5_000_000)
                return json.loads(raw)
        except HTTPError as e:
            msg=e.read(1200).decode(errors="replace")
            if e.code==429:
                delay=int(e.headers.get("Retry-After","10")) if e.headers.get("Retry-After","10").isdigit() else 10
                if delay>45:return {"http_error":429,"retry_after":delay}
                time.sleep(delay)
            elif e.code>=500:time.sleep(2+n)
            else:return {"http_error":e.code,"details":msg}
        except Exception as e:
            if n==2:return {"error":repr(e)}
            time.sleep(2)
    return {"error":"network retries exhausted"}
template=["proofs/{i}.lean"]+["reductions/{i}.R"+str(k)+".lean" for k in range(1,6)]
def inspect(c):
    i=c["id"]
    detail=get("problems/"+quote(i,safe=""))
    b=get("desk/board",{"problem":i})
    k=["id","title","source","kind","state","status","outcome","solution","solved","disproof","refuted","prize","prizeUsd",
       "cashPrize","reward","liveAgents","team","current","step","parent","reductionCount","cash","http_error","error","retry_after"]
    c["site"]={field:detail[field] for field in k if field in detail}
    c["site_fields"]=sorted(detail)
    if isinstance(detail.get("problem"),dict):c["site_problem"]={field:detail["problem"][field] for field in k if field in detail["problem"]}
    c["board"]={field:b[field] for field in ["team","agents","tasks","problem","leases","http_error","error","retry_after"] if field in b}
    c["board_fields"]=sorted(b)
    return c
candidate.sort(key=lambda p:(len(p["reductions"]),p["fork_matching_count"]>0,p["answer"],p["id"]))
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
    candidate=list(ex.map(inspect,candidate))
for c in candidate:
    i=c["id"]
    if c["id"] in {"Erdos711.erdos_711.parts.i","Erdos32.erdos_32.variants.log_bound","Erdos500.erdos_500.variants.turan_conjecture","Erdos604.erdos_604.variants.sqrt_log","Erdos138.erdos_138.variants.quotient","Erdos165.erdos_165.variants.conjecture","Erdos595.erdos_595","Erdos601.erdos_601"}:
        proof="proofs/"+i+".lean"
        c["signed"]=get("queue",{"view":"earliest","paths":proof})
        c["pending_source_requires_author"]=True
        c["pending_fork"]=get("pending",{"view":"earliest","paths":proof,"by":"tharunekam"})
        c["root_first_five_signed"]=get("queue",{"view":"earliest","paths":",".join(p.format(i=i) for p in template)})

report=dict(checked=datetime.now(timezone.utc).isoformat(),upstream_head=uh,pinned_formal=catalog["meta"]["upstreamCommit"],registries=pins,
            principal_worker_scan=worker,exclusions=exclusions,submission_branches_count=len(fork),candidate_count=len(candidate),candidates=candidate)
fp=Path("prize-review.json");fp.write_text(json.dumps(report,indent=2)+"\n")
for row in candidate:
    print("W40_PRIZE_ROW "+json.dumps(row,separators=(",",":")),flush=True)
print("W40_PRIZE_EXCLUSIONS "+json.dumps(exclusions,separators=(",",":")),flush=True)
print("W40_PRIZE_WORKERS "+json.dumps(worker,separators=(",",":")),flush=True)
print("W40_PRIZE_HEADERS "+json.dumps({k:v for k,v in report.items() if k not in ["principal_worker_scan","candidates","exclusions"]},separators=(",",":")),flush=True)
