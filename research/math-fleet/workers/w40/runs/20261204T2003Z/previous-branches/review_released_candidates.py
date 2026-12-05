"""Read public project state for prior released checkpoints without obtaining any claim."""
import base64
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
import time
import urllib.parse
import urllib.request

origin="https://www.lefttosolve.com/api/"
def get(endpoint,query=None):
    url=origin+endpoint+("?"+urllib.parse.urlencode(query) if query else "")
    err=None
    for attempt in range(3):
        try:
            with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":"math-fleet-prior-work-review","Accept":"application/json"}),timeout=22) as response:
                data=response.read(8*1024*1024)
                return {"http":response.status,"url":url,"sha256":hashlib.sha256(data).hexdigest(),"data":json.loads(data)}
        except (OSError,ValueError) as ex:
            err=str(ex)
            time.sleep(1+attempt)
    return {"url":url,"error":err}

def one(candidate):
    name=candidate["task"]
    paths=",".join(["proofs/"+name+".lean"]+["reductions/"+name+".R"+str(i)+".lean" for i in range(1,6)])
    problem=get("problems/"+urllib.parse.quote(name,safe=""))
    board=get("desk/board",{"problem":name})
    pending=get("pending",{"view":"earliest","paths":paths,"by":"tharunekam"})
    signed=get("queue",{"view":"earliest","paths":paths})
    data=problem.get("data",{})
    # Retain complete small public queue/board responses and status fields. Drop bulky statements and examples.
    def select(obj):
        keys={"id","problem_id","title","kind","solved","solution","refuted","blocked","liveAgents","prize","prizeUsd","cashPrize","reward","problem","team","source","status","state","outcome","difficulty","category"}
        if not isinstance(obj,dict):
            return obj
        return {k:select(v) if isinstance(v,dict) else v for k,v in obj.items() if k in keys}
    problem["available_fields"]=sorted(data) if isinstance(data,dict) else []
    problem["data"]=select(data)
    if "data" in board and isinstance(board["data"],dict):
        board["team"]=board["data"].get("team")
        board["data_keys"]=sorted(board["data"])
        board.pop("data")
    return {**candidate,"problem":problem,"public_desk":board,"earliest_external_pending_paths":pending,"earliest_signed_paths":signed}

initial=json.loads(Path(sys.argv[1]).read_text())
with ThreadPoolExecutor(max_workers=3) as ex:
    rows=list(ex.map(one,initial))
report={"checked_utc":datetime.now(timezone.utc).isoformat(),"scope":"Read-only triage of past released checkpoints. This neither claims a target nor clears generic upstream batches or live worker branches. The explicit original lease and full branch, signed and PR census must be refreshed before new work.","rows":rows}
raw=json.dumps(report,sort_keys=True,separators=(",",":")).encode()
Path("released-existing-work-census.json").write_bytes(raw)
for i in range(0,len(raw),7500):
    print("W40_RELEASED_TRIAGE_%03d="%(i//7500)+base64.b64encode(raw[i:i+7500]).decode())
print("W40_RELEASED_TRIAGE_SHA256="+hashlib.sha256(raw).hexdigest())
