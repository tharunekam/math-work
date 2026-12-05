"""Read exact existing Erdős 132 child statements, proof paths and public intake status."""
import json
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8", errors="replace")
repository = Path(sys.argv[1])
parents = {}
proofs = {}
reduction_re = re.compile(r"^erdos-132(?:\.R\d+\.H\d+)*\.R\d+$")
identifier_re = re.compile(r"^erdos-132(?:\.R\d+\.H\d+)*$")
hypothesis_re = re.compile(r"^def (H\d+)\s*:\s*Prop\s*:=\s*(.+?)(?=\n\s*\n|\n(?:theorem|lemma|end)\b|\Z)", re.MULTILINE | re.DOTALL)
for file in sorted((repository/"reductions").glob("erdos-132*.lean")):
    if reduction_re.fullmatch(file.stem):
        parents[file.stem] = {file.stem+"."+m[1]:m[2].strip() for m in hypothesis_re.finditer(file.read_text(encoding="utf-8"))}
for file in sorted((repository/"proofs").glob("erdos-132*.lean")):
    if identifier_re.fullmatch(file.stem):
        decls = re.findall(r"^\s*(?:theorem|lemma)\s+OMA\.(solution|disproof)\b",file.read_text(encoding="utf-8"),re.MULTILINE)
        proofs[file.stem] = decls
children = sorted(s for source in parents.values() for s in source)
print("CANONICAL_CHILDREN "+json.dumps({"reductions":parents,"proofs":proofs,"child_count":len(children),
      "step_disproof_enabled":(repository/"tools/step-disproofs-enabled").is_file()},ensure_ascii=False),flush=True)

def get(path,params=None):
    url="https://lefttosolve.com"+path
    if params:
        url+="?"+urllib.parse.urlencode(params)
    req=urllib.request.Request(url,headers={"User-Agent":"Erdos132-signed-child-read-audit","Accept":"application/json"})
    try:
        with urllib.request.urlopen(req,timeout=40) as r:
            body=json.load(r)
        return {"url":url,"data":body}
    except (ValueError,OSError,urllib.error.URLError) as exc:
        return {"url":url,"read_error":str(exc)}
live=get("/api/problems/erdos-132")
if "data" in live:
    problem=live["data"]
    def project(x):
        fields=("id","parent","k","problem_id","solved","status","outcome","polarity","refuted","ignored","points")
        return {k:x[k] for k in fields if k in x}
    live["data"]={"keys":list(problem),"root":project(problem),"steps":[project(t) for t in problem.get("steps",[])],
                  "step_count":len(problem.get("steps",[]))}
print("SITE_CHILDREN "+json.dumps(live,ensure_ascii=False),flush=True)
paths=",".join("proofs/"+name+".lean" for name in children)
queue=get("/api/queue",{"view":"earliest","paths":paths})
print("SITE_QUEUE "+json.dumps(queue,ensure_ascii=False),flush=True)
handles={"tharunekam","svengeboers","i-qedaudit","PhantasticUniverse"}
for row in queue.get("data",{}).get("earliest",{}).values():
    if row.get("handle"):
        handles.add(row["handle"])
def relevant(data):
    if isinstance(data,list):
        for item in data:
            yield from relevant(item)
    elif isinstance(data,dict):
        direct=[str(v).lower() for v in data.values() if isinstance(v,(str,int))]
        if any("erdos-132" in s or "erdős 132" in s or "erdos 132" in s for s in direct):
            yield {k:v for k,v in data.items() if isinstance(v,(str,int,bool)) or v is None}
        for item in data.values():
            if isinstance(item,(list,dict)):
                yield from relevant(item)
for handle in sorted(handles):
    reply=get("/api/pending", {"handle":handle})
    if "data" in reply:
        data=reply["data"]
        reply["data"]={"keys":list(data) if isinstance(data,dict) else None,"family_rows":list(relevant(data))}
    print("HANDLE_PENDING "+json.dumps({"handle":handle,**reply},ensure_ascii=False),flush=True)
