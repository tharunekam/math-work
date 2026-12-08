from base64 import b64encode
from hashlib import sha1
from pathlib import Path
from urllib.error import HTTPError
from urllib.parse import quote
from urllib.request import Request, urlopen
import json
import os
import sys
import time

degree = int(sys.argv[1])
if degree not in {210, 238, 336, 126, 90}:
    raise ValueError("degree outside the certified plan")
name = f"1119-cap-three-normal-degree-{degree}.json"
data = Path("receipt", name).read_bytes()
record = json.loads(data)
assert record["audit"]["degree"] == degree and record["audit"]["verified_scalar_orbit"] is True
assert record["certificate"]["degree"] == degree
path = "research/math-fleet/workers/w47/runs/a154258/six-spoke-shearer/reconstructed-inputs/" + name
branch = "research/math-fleet/w47"
url = "https://api.github.com/repos/tharunekam/math-work/contents/" + path
headers = {"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"}
blob = sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
for attempt in range(8):
    try:
        with urlopen(Request(url+"?ref="+quote(branch,safe=""),headers=headers),timeout=60) as response:
            existing = json.load(response)
        if existing["sha"] != blob:
            raise ValueError("Existing proof bytes differ; preserving both in the artifact")
        print("Already durable", path, blob)
        break
    except HTTPError as error:
        if error.code != 404:
            raise
    payload = {"message": f"A154258: certify the degree-{degree} joint Frobenius constraints using two exact ring calculations", "content":b64encode(data).decode(), "branch":branch}
    try:
        with urlopen(Request(url,headers=headers,method="PUT",data=json.dumps(payload).encode()),timeout=90) as response:
            saved = json.load(response)
        assert saved["content"]["sha"] == blob
        print(saved["commit"]["sha"],blob)
        break
    except HTTPError as error:
        if error.code not in {409,422,502,503,504} or attempt == 7:
            raise
        time.sleep(2+attempt)
else:
    raise RuntimeError("could not persist certificate")
