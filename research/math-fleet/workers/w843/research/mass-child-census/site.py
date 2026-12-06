"""Read original public production records for the mass target and signed paths."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import sys
import time
from urllib.parse import urlencode
from urllib.request import Request, urlopen

root = Path(sys.argv[1])
root.mkdir(parents=True,exist_ok=True)
groups = json.loads(Path(sys.argv[2]).read_bytes())
paths = list(dict.fromkeys(p for group in groups.values() for p in group))
api = "https://www.lefttosolve.com/api/"
parent = "Erdos687.erdos_687.parts.iii.R3.H1.R1.H1"
mass = "Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R1.H1"
def timestamp():
    return datetime.now(timezone.utc).isoformat(timespec="milliseconds").replace("+00:00","Z")
def record(label,url):
    began = timestamp()
    req = Request(url,headers={"Accept":"application/json","User-Agent":"open-math-agents public readback"})
    for attempt in range(3):
        try:
            with urlopen(req,timeout=45) as response:
                raw = response.read()
                meta = {"start":began,"end":timestamp(),"request":url,"url":response.geturl(),
                        "status":response.status,"headers":dict(response.headers.items()),
                        "bytes":len(raw),"sha256":sha256(raw).hexdigest()}
            break
        except OSError:
            if attempt==2: raise
            time.sleep(3*(attempt+1))
    (root/(label+".body.json")).write_bytes(raw)
    (root/(label+".http.json")).write_text(json.dumps(meta,indent=2)+"\n")
    return json.loads(raw), meta
for name in [parent,mass]:
    obj, meta = record("registered-"+name,api+"problems/"+name)
    assert obj.get("proofFile")=="proofs/"+name+".lean" and obj.get("kind")=="step",obj
    print("REGISTERED",meta["end"],json.dumps({k:obj.get(k) for k in ["id","status","solved","refuted","proofFile","parent","liveAgents"]}),flush=True)
signed, meta = record("signed-six",api+"submissions/fe43ccb89e449221d4f9f600")
print("SIGNED",meta["end"],json.dumps(signed,separators=(",",":")),flush=True)
out = {}
for label, endpoint, extra in [("actual","queue",{}),("tracked","pending",{"by":"no-author-"})]:
    all_rows = {}
    for offset in range(0,len(paths),10):
        chunk = paths[offset:offset+10]
        args = {"view":"earliest","paths":",".join(chunk),**extra}
        obj, meta = record(label+"-"+str(offset//10),api+endpoint+"?"+urlencode(args))
        rows = obj.get("earliest")
        if not isinstance(rows,dict): raise ValueError(("unexpected earliest response",obj))
        if any(key not in chunk for key in rows): raise ValueError("the response includes a path outside its request")
        all_rows.update(rows)
        print("EARLIEST",meta["end"],label,json.dumps(rows,separators=(",",":")),flush=True)
    out[label] = all_rows
summary={"observed":timestamp(),"paths":paths,"groups":groups,"receipt_batch":"fe43ccb89e449221d4f9f600","earliest":out}
(root/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
print("PRODUCTION_RESULT",json.dumps(summary,separators=(",",":")),flush=True)
