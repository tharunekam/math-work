"""Extract every newly authenticated source and priority from an immutable reconciliation ZIP."""
import hashlib
import json
from pathlib import Path
import urllib.request
import os
import zipfile
from io import BytesIO
aid=15984192641
url=f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{aid}/zip"
headers={"Accept":"application/vnd.github+json","Authorization":"Bearer "+os.environ["GH_TOKEN"],"User-Agent":"math-work-signed-ledger-reconciliation"}
with urllib.request.urlopen(urllib.request.Request(url,headers=headers), timeout=40) as response:
    archive=response.read()
assert hashlib.sha256(archive).hexdigest()=="d14d02b3bd0de4b4d8194221cc428d59abdda9a03fe6d267cfad6cc72e4e4976"
with zipfile.ZipFile(BytesIO(archive)) as zip_file:
    data=json.loads(zip_file.read("fleet-signed-live.json"))
assert data["complete"] is True
for q in data["queries"]:
    for path in q["paths"]:
        if "H3.R1.H4.R1.H2.R1" in path:
            earliest=q["response"]["earliest"]
            print("W245_PRIORITY",q["api"],path,json.dumps(earliest.get(path)),flush=True)
for fid in sorted(data["summary"]["new_envelopes"]):
    record=data["submissions"][fid]
    for row in record["receipts"]:
        print("VERIFIED_ROW",json.dumps({k:row.get(k) for k in ("path","seq","submission","sha256","gitBlob","state","landed","entryHash","receivedAt")},separators=(",",":")),flush=True)
print("SOURCE",data["ready_head"],data["ready_blob"],data["finished_at"],flush=True)
