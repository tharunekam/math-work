"""Read the registered target, every ancestor proof, and every legal reduction number at the target and its direct parent."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime,timezone
from pathlib import Path
from urllib.parse import urlencode
import json, subprocess, sys
base=Path(__file__).parent
t=json.loads((base/"target-review.json").read_bytes())["problem"]
parts=t.split(".")
names=[".".join(parts[:i+1]) for i in range(1,len(parts)) if i==1 or parts[i].startswith("H")]
numbers=[str(i) for i in range(1,100)]+[f"{i:02d}" for i in range(1,10)]
paths=["proofs/"+s+".lean" for s in names]
paths+=["reductions/"+s+".R"+n+".lean" for s in names[-2:] for n in numbers]
queries=[]
for start in range(0,len(paths),32):
 group=paths[start:start+32]
 for n,who in (("queue",""),("pending","tharunekam"),("pending","lefttosolve2")):
  args={"view":"earliest","paths":",".join(group)}
  if who:args["by"]=who
  queries.append((n+((":"+who) if who else ""),group,"https://www.lefttosolve.com/api/"+n+"?"+urlencode(args)))
queries.append(("desk",[],"https://www.lefttosolve.com/api/problems/"+t))
now=lambda:datetime.now(timezone.utc).isoformat()
def fetch(q):
 name,group,url=q
 stamp=now();r=subprocess.run(["curl","-sSL","--retry","1","--max-time","25","-w","\n%{http_code}",url],capture_output=True)
 body,_,http=r.stdout.rpartition(b"\n")
 if r.returncode or http!=b"200":raise RuntimeError(f"{name}: {http.decode()}, curl exit {r.returncode}")
 data=json.loads(body)
 if name=="desk":
  assert data["id"]==t
  data={k:data.get(k) for k in ("id","solved","refuted","blocked","liveAgents","kind","status","reductions","children")}
 else:
  assert isinstance(data.get("earliest"),dict) and (name!="queue" or data["live"] is True)
  assert set(data["earliest"])<=set(group)
 return {"source":name,"requested":group,"started":stamp,"finished":now(),"response":data}
st=now()
with ThreadPoolExecutor(3) as pool:records=list(pool.map(fetch,queries))
out={"target":t,"started":st,"finished":now(),"ancestor_ids":names,"path_count":len(paths),"reads":records}
Path(sys.argv[1]).write_text(json.dumps(out,indent=2)+"\n")
print("paths",len(paths),"reads",len(records),[(r["source"],r["response"].get("earliest",r["response"])) for r in records if r["response"].get("earliest") or r["source"]=="desk"])
print("provider snapshot fields",set().union(*(r["response"] for r in records if r["source"].startswith("pending"))))
