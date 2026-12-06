"""Extract every newly authenticated source and priority from an immutable reconciliation ZIP."""
import hashlib
import json
from pathlib import Path
import subprocess
import zipfile
from io import BytesIO
import urllib.request
submission="d2cbe96be4ced0b535dda4f3"
url=f"https://lefttosolve.com/api/submissions/{submission}"
with urllib.request.urlopen(urllib.request.Request(url,headers={"Accept":"application/json","User-Agent":"math-work-public-verdict-read/1"}),timeout=35) as response:
    site=json.load(response)
assert site["id"]==submission and site["handle"]=="tharunekam"
rejected=next(r for r in site["receipts"] if r["seq"]==15209)
assert rejected["sha256"]=="5797296f2a0dcd2ae70c8c5be1ea6d8acc6ec740e530db0e2dd9a845a58c6107"
print("EXACT_W11_VERDICT",json.dumps(rejected),flush=True)
aid=16005194123
archive=subprocess.check_output(["gh","api",f"repos/tharunekam/math-work/actions/artifacts/{aid}/zip"])
assert hashlib.sha256(archive).hexdigest()=="900fb3f54ce43409b8a171f24e11dd52576180bb9f7da3745346c41ba67dced2"
with zipfile.ZipFile(BytesIO(archive)) as zip_file:
    data=json.loads(zip_file.read("fleet-signed-live.json"))
assert data["complete"] is True
assert rejected["entryHash"]==next(r for r in data["submissions"][submission]["receipts"] if r["seq"]==15209)["entryHash"]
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
