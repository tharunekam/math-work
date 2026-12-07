"""Retire the four W844 alternatives named by their original owner."""
import base64
import hashlib
import json
import os
import urllib.error
import urllib.request

def request(path,method="GET"):
    req=urllib.request.Request("https://api.github.com/repos/tharunekam/math-work/"+path,
        headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"User-Agent":"w101-w844-receipt-reconciliation",
                 "Accept":"application/vnd.github+json"},method=method)
    with urllib.request.urlopen(req,timeout=30) as response:
        raw=response.read()
        return json.loads(raw) if raw.strip() else {"status":response.status}

sample=request("actions/runs/47724906340")
jobs=request("actions/runs/47724906340/jobs?per_page=100")
assert sample["head_branch"]=="research/math-fleet/w844" and sample["conclusion"]=="success"
assert any(j["id"]==146320795183 and j["conclusion"]=="success" for j in jobs["jobs"])
sha="5542db48673f07309663eecea57c4787d6a9407f"
raw=base64.b64decode(request("git/blobs/"+sha)["content"])
assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==sha
envelope=json.loads(raw)
verdict=json.loads(envelope["files"]["verdict.json"])
assert envelope["workflow_run"]=="47724906340" and envelope["files"]["check.exit"].strip()=="0"
assert verdict["file"]=="proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.lean" and verdict["verdict"]=="accepted" and verdict["ok"]
for run in (47724906262,47744606996,47774089760,47785472667):
    item=request(f"actions/runs/{run}")
    jobs=request(f"actions/runs/{run}/jobs?per_page=100")
    if (item["head_branch"]=="research/math-fleet/w844" and item["status"]=="queued"
        and 0<len(jobs["jobs"])==jobs["total_count"] and all(j["status"]=="queued" for j in jobs["jobs"])):
        try:
            reply=request(f"actions/runs/{run}/cancel","POST")
            print(run,reply,flush=True)
        except urllib.error.HTTPError as error:
            print(run,"cancel response",error.code,flush=True)
    else:
        print(run,"current state",item["status"],item["conclusion"],flush=True)
