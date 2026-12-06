"""Read the signed and ordinary filing ledgers for the five files in intakes 372 to 374."""
import base64
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import runpy
import re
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
expected_sha256 = {
    "proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H2.lean": "c3a6a2e7481bc38215742105b8e8a87fff714194ea9c4646fd0ea07e72dc31c1",
    "reductions/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.lean": "239d4500d99853c084b97b6e6239c4e5f734ae004e5d8a030a9eceb2c93ed921",
    "proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H1.lean": "96705b5b542387774e0db5e55af48ac4ed9aa9f74cd530f23a4962e7f6b9eba7",
    "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean": "92f51e606abfeb53726f8cf9ba435a85e793302ac55022eff7e0a56a903b90c4",
    "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.lean": "593c2c8bdb1a9e76a495628e329e260b3e16cfab10af307c703922f712f621fb"
}
by_sequence = {}
manifests = {}
bindings = {}
for path, row in signed.items():
    if not isinstance(row, dict) or type(row.get("seq")) is not int:
        continue
    seq = row["seq"]
    item = read("/api/receipts", after=seq - 1, limit=1)
    by_sequence[str(seq)] = item
    for rec in item["body"].get("receipts", []):
        if not isinstance(rec, dict) or rec.get("seq") != seq:
            continue
        line = rec.get("line", "")
        parts = line.split(" ")
        if len(parts) != 10 or parts[0] != "r1" or parts[1] != str(seq):
            continue
        _, _, received, handle, ledger_path, blob, digest, sid, sig, previous = parts
        valid_hash = hashlib.sha256(line.encode()).hexdigest() == rec.get("entryHash")
        bindings[path] = {"seq": seq, "received": received, "handle": handle, "path": ledger_path,
                          "blob": blob, "sha256": digest, "submission": sid, "entryHash": rec.get("entryHash"),
                          "hash_valid": valid_hash, "exact_path": ledger_path == path,
                          "ours": handle == "tharunekam" and blob == files.get(path)
                                  and digest == expected_sha256.get(path)}
        if valid_hash and ledger_path == path and re.fullmatch(r"[0-9a-f]{24}", sid):
            if sid not in manifests:
                manifests[sid] = read("/api/submissions/" + sid)
            public = manifests[sid]["body"]
            match = next((r for r in public.get("receipts", [])
                          if r.get("seq") == seq and r.get("path") == path), None)
            bindings[path]["manifest_binding"] = bool(match and public.get("id") == sid
                and str(match.get("gitBlob")) == blob and match.get("sha256") == digest)
            if match:
                bindings[path]["state"] = match.get("state")
                bindings[path]["reason"] = match.get("reason")

valid = all(views[key]["status"] == 200 and isinstance(views[key]["body"].get("earliest"), dict)
            for key in ("signed_all", "ordinary_excluding_owner", "ordinary_excluding_bot"))
valid = valid and views["signed_all"]["body"].get("live") is True
control = views["known_signed_control"]
control_found = any(isinstance(row, dict) and row.get("seq") == 46949
                    and row.get("entryHash") == "429addd09ff448434a757dfb4a7a4c07c820a09dd0f1ed7ebadb2f1d607a38d0"
                    and hashlib.sha256(row.get("line", "").encode()).hexdigest() == row.get("entryHash")
                    for row in control["body"].get("receipts", []))
record={"started":start,"finished":stamp(),"source":os.environ["GITHUB_SHA"],"publisher":os.environ["PUBLISHER"],
        "expected_files":files,"views":views,"sequence_records":by_sequence,"submissions":manifests,"bindings":bindings,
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
