"""Read already-signed original transactions and the current public problem details."""
import base64
import hashlib
import json
from pathlib import Path
import sys
from urllib.error import HTTPError
from urllib.request import Request, urlopen
from datetime import datetime, timezone

out = Path(sys.argv[1]) / "production"
out.mkdir(parents=True, exist_ok=True)
paths = {
    "w141": "/api/submissions/fe43ccb89e449221d4f9f600",
    "w402": "/api/submissions/80668e03486b44d69ca1bee1",
    "w402-problem": "/api/problems/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1",
}
rows = []
for name, path in paths.items():
    url = "https://www.lefttosolve.com" + path
    rec = {"name":name, "url":url, "observed":datetime.now(timezone.utc).isoformat()}
    try:
        request = Request(url, headers={"Accept":"application/json","User-Agent":"math-fleet-w402/1.0"})
        try:
            reply = urlopen(request, timeout=15)
        except HTTPError as error:
            reply = error
        with reply:
            raw = reply.read()
            rec.update(status=reply.status, http_date=reply.headers.get("Date"),
                       bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest())
        (out/(name+".raw")).write_bytes(raw)
        if rec["status"] == 200 and len(raw)<50000:
            print("W402_PUBLIC_ORIGINAL", name, base64.b64encode(raw).decode("ascii"))
    except OSError as error:
        rec["error"] = str(error)
    rows.append(rec)
(out/"observations.json").write_text(json.dumps(rows,indent=2)+"\n")
print(json.dumps(rows))
