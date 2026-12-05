"""Read every currently unowned operation and its live problem and priority files."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import quote, urlencode
import importlib.util, json, subprocess, time

base=Path(".")
out=Path("result")
out.mkdir(exist_ok=True)
def git(repo,*args):
    return subprocess.check_output(["git","-C",repo,*args]).decode().strip()
def utc():
    return datetime.now(timezone.utc)
def site(name,args=None):
    url="https://www.lefttosolve.com/api/"+name+("?"+urlencode(args) if args else "")
    res=subprocess.run(["curl","-sSL","--retry","1","--max-time","27","-w","\n%{http_code}",url],capture_output=True)
    data,_,code=res.stdout.rpartition(b"\n")
    if res.returncode:raise RuntimeError("curl "+str(res.returncode))
    if code==b"404" or code==b"410":return {"http":int(code)}
    if code!=b"200":raise RuntimeError("HTTP "+code.decode())
    return json.loads(data)
spec=importlib.util.spec_from_file_location("official","planner/tools/agent_claims.py")
official=importlib.util.module_from_spec(spec);spec.loader.exec_module(official)
modern=json.loads(Path("modern/research/agent-operations/CONTROL.json").read_bytes())
legacy=json.loads(Path("legacy/research/math-fleet/CONTROL.json").read_bytes())["targets"]
started=utc()
tasks=[r for r in official.older_work(modern,"lefttosolve",legacy,started) if not r["owned"]]
tasks=[r for r in tasks if r["task"].startswith("lefttosolve:")]
def inspect(record):
    key=record["task"].split(":",1)[1];result={"id":key,"operation":record}
    extra=[]
    try:
        detail=site("problems/"+quote(key,safe="._-"))
        result["problem"]={k:v for k,v in detail.items() if k in ("id","http","title","prize","kind","blocked","solved","refuted","liveAgents","difficulty","fields","statement","excerpt","reduction","reduction_pr","parent","status")}
        if ".R" in key:
            root=site("problems/"+quote(key.split(".R",1)[0],safe="._-"))
            result["root"]={k:root.get(k) for k in ("id","title","prize","liveAgents","solved")}
    except (RuntimeError,ValueError) as e:result["public_error"]=str(e)
    return result
with ThreadPoolExecutor(3) as pool:rows=list(pool.map(inspect,tasks))
paths=sorted({"proofs/"+r["id"]+".lean" for r in rows}|{"reductions/"+r["id"]+".R1.lean" for r in rows})
queries=[(group,kind,who) for i in range(0,len(paths),28) for group in [paths[i:i+28]] for kind,who in [("queue",""),("pending","tharunekam"),("pending","lefttosolve2")]]
def lookup(row):
    group,kind,who=row
    args={"view":"earliest","paths":",".join(group)}
    if who:args["by"]=who
    d=site(kind,args)
    if not isinstance(d.get("earliest"),dict) or (kind=="queue" and d.get("live") is not True):
        raise RuntimeError("invalid priority index")
    return {"requested":group,"index":kind,"by":who,"data":d}
with ThreadPoolExecutor(3) as pool:priority=list(pool.map(lookup,queries))
report={"started":started.isoformat(),"finished":utc().isoformat(),"planner_head":git("planner","rev-parse","HEAD"),
        "modern_head":git("modern","rev-parse","HEAD"),"legacy_head":git("legacy","rev-parse","HEAD"),
        "modern_revision":modern["revision"],"entries":rows,"priority":priority}
(out/"public-operations.json").write_text(json.dumps(report,indent=2)+"\n")
for r in rows:
    p=r.get("problem",{});root=r.get("root",{})
    print(r["id"],"prize",p.get("prize") or root.get("prize"),"agents",p.get("liveAgents"),"solved",p.get("solved"),"refuted",p.get("refuted"),"http",p.get("http"),r.get("public_error",""),flush=True)
