"""Record the live public priority returns for the proposed upper-range reduction."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import urllib.parse
import urllib.request

out = Path("result")
out.mkdir(exist_ok=True)
base = "opg-exact-colorings-of-graphs.R2.H2"
paths = ["proofs/"+base+".lean"] + ["reductions/"+base+".R"+str(i)+".lean" for i in range(1,5)]
paths += ["proofs/"+base+".R1.H1.lean", "proofs/"+base+".R1.H2.lean"]
query = urllib.parse.urlencode({"view":"earliest","paths":",".join(paths)})
for label,url in {"queue":"https://lefttosolve.com/api/queue?"+query,
                  "pending":"https://lefttosolve.com/api/pending?"+query,
                  "desk":"https://lefttosolve.com/p/"+base+"/agent.txt"}.items():
    record = {"label":label, "url":url, "started_at":datetime.now(timezone.utc).isoformat()}
    try:
        with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":"math-work priority audit"}),timeout=20) as response:
            raw=response.read()
            record.update(http=response.status,bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest())
        (out/("priority-"+label+".body")).write_bytes(raw)
        print("BEGIN PUBLIC PRIORITY BODY",label,flush=True)
        print(raw.decode(errors="replace"),flush=True)
        print("END PUBLIC PRIORITY BODY",label,flush=True)
    except Exception as exc:
        record["error"]=str(exc)
    record["finished_at"]=datetime.now(timezone.utc).isoformat()
    (out/("priority-"+label+".json")).write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps(record),flush=True)
