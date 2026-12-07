"""Capture the public status of the two original signed submissions."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen
out=Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
for group,identifier in [("w141","fe43ccb89e449221d4f9f600"),("w402","80668e03486b44d69ca1bee1")]:
    url="https://www.lefttosolve.com/api/submissions/"+identifier
    raw=b""
    record={"url":url, "time":datetime.now(timezone.utc).isoformat()}
    try:
        with urlopen(Request(url,headers={"Accept":"application/json","User-Agent":"math-fleet-w402/1.0"}),timeout=40) as response:
            raw=response.read()
            record.update(status=response.status,http_date=response.headers.get("Date"),kind=response.headers.get("Content-Type"))
    except HTTPError as exc:
        raw=exc.read()
        record.update(status=exc.code,http_date=exc.headers.get("Date"))
    except (OSError,URLError) as exc:
        record["error"]=str(exc)
    record["sha256"]=hashlib.sha256(raw).hexdigest()
    (out/(group+".raw")).write_bytes(raw)
    (out/(group+".json")).write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps(record),flush=True)
