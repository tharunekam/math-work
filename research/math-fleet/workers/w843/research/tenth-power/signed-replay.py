"""Capture original read-only submission status during an actual kernel run."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import urllib.parse
import urllib.request

out = Path("results/provider")
out.mkdir(parents=True,exist_ok=True)
base = "https://www.lefttosolve.com/api"
paths = json.loads(Path(__file__).with_name("full-contract.json").read_bytes())["publication_paths"]
assert len(paths) == 5 and len(set(paths)) == 5
urls = {
    "w241-w141": base+"/submissions/fe43ccb89e449221d4f9f600",
    "w241-second-signed-packet": base+"/submissions/f78b710b25e2b2aac38e95d9",
    "w402": base+"/submissions/80668e03486b44d69ca1bee1",
    "ours-and-all-authors": base+"/queue?"+urllib.parse.urlencode({"view":"earliest","paths":",".join(paths)}),
    "all-pending": base+"/pending?"+urllib.parse.urlencode({"view":"earliest","by":"no-author-","paths":",".join(paths)}),
}
rows = {}
for key,url in urls.items():
    row = {"url":url,"started":datetime.now(timezone.utc).isoformat()}
    try:
        req = urllib.request.Request(url,headers={"Accept":"application/json","User-Agent":"math-work-W843-evidence"})
        with urllib.request.urlopen(req,timeout=20) as response:
            raw=response.read()
            row["http_status"]=response.status
        row["observed"]=datetime.now(timezone.utc).isoformat()
        row["sha256"]=sha256(raw).hexdigest()
        (out/(key+".raw.json")).write_bytes(raw)
        parsed=json.loads(raw)
        if not isinstance(parsed,dict): raise ValueError("expected provider JSON object")
        row["keys"]=sorted(parsed)
        row["json"]=parsed
    except Exception as error:
        row["error"]=repr(error)
    rows[key]=row
    print("W843_PUBLIC_PROVIDER",key,json.dumps(row,ensure_ascii=False),flush=True)
(out/"observation.json").write_text(json.dumps(rows,indent=2,ensure_ascii=False)+"\n",encoding="utf-8",newline="\n")
