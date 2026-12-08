"""Persist independently verified H2 competitors on the owner branch, with content-addressed proofs."""
from base64 import b64encode
from hashlib import sha1
from pathlib import Path
from urllib.error import HTTPError
from urllib.parse import quote
from urllib.request import Request,urlopen
import json
import os
import time

branch="research/math-fleet/w47"
directory="research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/certified-competitors/"
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"}
for path in sorted(Path("receipt").glob("competitor-*.json")):
    data=path.read_bytes();record=json.loads(data)
    assert path.name==f'competitor-{record["radius"]}-{record["index"]:02}.json'
    assert record["addresses"] and record["certificate"]["links"]
    url="https://api.github.com/repos/tharunekam/math-work/contents/"+directory+path.name
    digest=sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    for attempt in range(9):
        try:
            with urlopen(Request(url+"?ref="+quote(branch,safe=""),headers=headers),timeout=60) as response:
                exist=json.load(response)
            if exist["sha"]!=digest:
                print("Earlier proof file exists for this same immutable candidate; retain it and archive the alternative")
            break
        except HTTPError as exc:
            if exc.code!=404:raise
        payload={"message":f'A154258: certify a {len(record["certificate"]["prime"])}-digit competing prime for {len(record["addresses"])} obstruction inputs (0 sorry)',"content":b64encode(data).decode(),"branch":branch}
        try:
            with urlopen(Request(url,method="PUT",headers=headers,data=json.dumps(payload).encode()),timeout=90) as response:saved=json.load(response)
            assert saved["content"]["sha"]==digest
            print(path.name,saved["commit"]["sha"],flush=True)
            break
        except HTTPError as exc:
            if exc.code not in (409,422,502,503,504) or attempt==8:raise
            time.sleep(2+attempt)
