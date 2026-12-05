"""Read the project's public solved index and bind matching rows to earlier exact target IDs."""
import base64
from datetime import datetime, timezone
import gzip
import hashlib
import json
from pathlib import Path
import sys
import time
import urllib.request

prior = json.loads(Path(sys.argv[1]).read_text())
ids = {Path(f["path"]).stem for pr in prior["pull_requests"] if not pr["proposal"] for f in pr["files"] if f["path"].startswith("proofs/")}
ids.update(sys.argv[2:])
observations = []
for url in ["https://www.lefttosolve.com/api/solved", "https://lefttosolve.com/api/solved"]:
    try:
        req = urllib.request.Request(url,headers={"User-Agent":"math-work-prior-branch-verifier/1.0","Accept":"application/json","Accept-Encoding":"gzip"})
        with urllib.request.urlopen(req,timeout=65) as resp:
            payload=resp.read(190*1024*1024)
            if resp.headers.get("Content-Encoding") == "gzip":
                payload = gzip.decompress(payload)
            data=json.loads(payload)
            rows=data["solved"]
            if data["count"] != len(rows):
                raise ValueError("solved count is inconsistent with payload")
            selected=[{k:v for k,v in x.items() if k in {"problem_id","pr_url","polarity","solved_at","kind","outcome","step","solver_handle","agent","via_reduction","method"}} for x in rows if x.get("problem_id") in ids]
            observations.append({"url":url,"final_url":resp.url,"status":resp.status,"source_count":len(rows),"source_sha256":hashlib.sha256(payload).hexdigest(),"selected":selected,"http_date":resp.headers.get("Date")})
            break
    except (OSError,ValueError,KeyError) as ex:
        observations.append({"url":url,"error":str(ex)[:600]})
        time.sleep(3)
result={"queried":sorted(ids),"checked_utc":datetime.now(timezone.utc).isoformat(),"observations":observations}
raw=json.dumps(result,sort_keys=True,separators=(",",":")).encode()
Path("official-site-previous-closures.json").write_bytes(raw)
for i in range(0,len(raw),7500):
    print("W40_SITE_%03d=" % (i//7500)+base64.b64encode(raw[i:i+7500]).decode())
print("W40_SITE_SHA256=" + hashlib.sha256(raw).hexdigest())
if not any(x.get("status") == 200 for x in observations):
    sys.exit(2)
