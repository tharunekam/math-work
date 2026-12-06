"""Record the two original site-provider priority maps for the six verified files."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import sys
from urllib.parse import urlencode
from urllib.request import Request, urlopen

guard, directory = (Path(a) for a in sys.argv[1:])
directory.mkdir(parents=True,exist_ok=True)
paths = [item["path"] for item in json.loads(guard.read_bytes())["files"]]
if len(paths) != 6 or len(set(paths)) != 6:
    raise ValueError("unexpected packet")
records = {}
for category, endpoint, extra in [("signed_actual","queue",{}), ("pr_actual","pending",{"by":"no-author-"})]:
    query = urlencode({"view":"earliest","paths":",".join(paths),**extra})
    url = "https://www.lefttosolve.com/api/"+endpoint+"?"+query
    request = Request(url, headers={"Accept":"application/json","User-Agent":"bounded-graph-publication-readback"})
    with urlopen(request,timeout=30) as response:
        raw = response.read()
        status = response.status
        headers = dict(response.headers.items())
    (directory/(category+".body")).write_bytes(raw)
    (directory/(category+".headers.json")).write_text(json.dumps(headers,indent=2)+"\n")
    value = json.loads(raw)
    if status != 200 or not isinstance(value.get("earliest"),dict):
        raise ValueError("invalid source-service response")
    records[category] = value
    print("W402_PROVIDER_BYTES", category, hashlib.sha256(raw).hexdigest(), headers.get("Date"), flush=True)
records["as_of"] = datetime.now(timezone.utc).isoformat()
records["paths"] = paths
(directory/"priority.json").write_text(json.dumps(records,indent=2)+"\n")
print("W402_SIX_PRODUCTION "+json.dumps(records),flush=True)
