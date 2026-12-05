"""Check every legal direct submission path for the candidate cash handoffs."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime,timezone
from pathlib import Path
from urllib.parse import urlencode
import json,subprocess
from cash_handoff_branches import census

def now():return datetime.now(timezone.utc).isoformat()
numbers=[str(n) for n in range(1,100)]+[f"{n:02d}" for n in range(1,10)]
ancestors=sorted(set(census.CANDIDATES)|census.ANCESTORS)
paths=sorted({p for root in ancestors for p in ["proofs/"+root+".lean",*["reductions/"+root+".R"+n+".lean" for n in numbers]]})
groups=[]
active=[]
for path in paths:
    if active and (len(active)>=125 or len(urlencode({"paths":",".join([*active,path])}))>4800):
        groups.append(active);active=[]
    active.append(path)
if active:groups.append(active)
def fetch(task):
    kind,who,group=task
    args={"view":"earliest","paths":",".join(group)}
    if who:args["by"]=who
    r=subprocess.run(["curl","-fsSL","--max-time","24","--retry","1","https://www.lefttosolve.com/api/"+kind+"?"+urlencode(args)],capture_output=True)
    if r.returncode:raise RuntimeError(kind+" HTTP transfer failed")
    data=json.loads(r.stdout)
    if not isinstance(data.get("earliest"),dict) or (kind=="queue" and data.get("live") is not True):
        raise ValueError("invalid priority index")
    if not set(data["earliest"])<=set(group):raise ValueError("unrequested path in priority index")
    return {"source":kind,"by":who,"paths":group,"response":data,"read":now()}
jobs=[(kind,who,group) for group in groups for kind,who in [("queue",""),("pending","tharunekam"),("pending","lefttosolve2")]]
start=now()
with ThreadPoolExecutor(3) as ex:rows=list(ex.map(fetch,jobs))
out=Path("result");out.mkdir(exist_ok=True)
record={"started":start,"finished":now(),"candidates":census.CANDIDATES,"ancestors":ancestors,
 "path_count":len(paths),"groups":len(groups),"reads":rows}
(out/"cash-submission-paths.json").write_text(json.dumps(record,separators=(",",":"))+"\n")
for root in census.CANDIDATES:
    target={"proofs/"+root+".lean",*["reductions/"+root+".R"+n+".lean" for n in numbers]}
    hits={k for row in rows for k in row["response"]["earliest"] if k in target}
    print(root,len(hits),sorted(hits),flush=True)
