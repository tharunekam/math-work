"""Read the signed and ordinary filing ledgers for the five files in intakes 372 to 374."""
import base64
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import runpy
import time
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from urllib.error import HTTPError

files = {
    "reductions/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.lean": "ac1d08fd85aae888c3d94b7dd2608802e407f0dc",
    "proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H1.lean": "084f907c86b9c9457897b1eed9f4c2e2430018ed",
    "proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.lean": "94e053771925b0e0a451c297a9dfc8d58640070f",
    "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean": "24f15447a7c5f1482f8f9a791a2ef76b6a321cf5",
    "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.lean": "7ec258cbbb6889bf59879ea0e543fabd9c36b496"
}
sender = runpy.run_path("publisher/tools/oma_publish.py", run_name="pinned_publisher_reader")
site_read = sender["site_request"]
def stamp(): return datetime.now(timezone.utc).isoformat()

def read(endpoint, **params):
    path = endpoint + ("?"+urlencode(params) if params else "")
    status, data = site_read(path)
    return {"at":stamp(), "path":path, "status":status, "body":data}

def priority(kind, owner=None):
    params = {"view":"earliest", "paths":",".join(files)}
    if owner:
        params["by"]=owner
    return read("/api/"+kind, **params)

start = stamp()
with ThreadPoolExecutor(max_workers=4) as pool:
    jobs = {"signed_all":pool.submit(priority,"queue"),
            "ordinary_excluding_owner":pool.submit(priority,"pending","tharunekam"),
            "ordinary_excluding_bot":pool.submit(priority,"pending","lefttosolve2"),
            "known_signed_control":pool.submit(read,"/api/receipts", after=46948, limit=1)}
    views={name:f.result() for name,f in jobs.items()}
signed = views["signed_all"]["body"].get("earliest", {})
by_sequence = {}
manifests = {}
for path,row in signed.items():
    if isinstance(row,dict) and isinstance(row.get("seq"),int):
        seq=row["seq"]
        item = read("/api/receipts", after=seq-1, limit=1)
        by_sequence[str(seq)] = item
        for value in item["body"].values():
            if isinstance(value,list):
                for rec in value:
                    if isinstance(rec,dict) and rec.get("seq")==seq and isinstance(rec.get("submission"),str):
                        sid=rec["submission"]
                        if sid not in manifests:
                            manifests[sid]=read("/api/submissions/"+sid)
    if isinstance(row,dict) and isinstance(row.get("submission"),str):
        sid=row["submission"]
        if sid not in manifests:
            manifests[sid]=read("/api/submissions/"+sid)
valid=all(views[key]["status"]==200 and isinstance(views[key]["body"].get("earliest"),dict)
          for key in ("signed_all","ordinary_excluding_owner","ordinary_excluding_bot"))
control=views["known_signed_control"]
control_found=any(isinstance(v,list) and any(isinstance(row,dict) and row.get("seq")==46949 for row in v)
                  for v in control["body"].values())
record={"started":start,"finished":stamp(),"source":os.environ["GITHUB_SHA"],"publisher":os.environ["PUBLISHER"],
        "expected_files":files,"views":views,"sequence_records":by_sequence,"submissions":manifests,
        "three_views_valid":valid,"known_receipt_read":control_found,"method":"Unauthenticated HTTPS GET via the pinned publisher's site_request. No signing or submission."}
raw=(json.dumps(record,indent=2,ensure_ascii=False)+"\n").encode()
Path("five-path-public-read.json").write_bytes(raw)
run=os.environ["GITHUB_RUN_ID"]+"-"+os.environ["GITHUB_RUN_ATTEMPT"]
name="research/math-fleet/workers/w854/publication/live/intakes-372-374-"+run+".json"
url="https://api.github.com/repos/"+os.environ["GITHUB_REPOSITORY"]+"/contents/"+name
payload=json.dumps({"message":"A247824 and Erdős 1052: archive five fresh signed and ordinary filing receipts [skip ci]",
                    "branch":"research/math-fleet/w854","content":base64.b64encode(raw).decode()}).encode()
headers={"Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],"Accept":"application/vnd.github+json",
         "User-Agent":"math-work-public-read","Content-Type":"application/json"}
for attempt in range(5):
    try:
        with urlopen(Request(url,data=payload,method="PUT",headers=headers),timeout=30) as response:
            commit=json.load(response)["commit"]["sha"]
        break
    except HTTPError as error:
        if attempt==4 or error.code not in (409,422,502,503): raise
        time.sleep(2**attempt)
print(json.dumps({"commit":commit,"finished":record["finished"],"signed":signed,"priority_views_valid":valid,
                  "control":control_found},ensure_ascii=False),flush=True)
if not valid or not control_found:
    raise SystemExit(1)
