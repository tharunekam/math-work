"""Create immutable Git blobs for the exact originals and their independently checked receipts."""
from base64 import b64encode
from hashlib import sha1, sha256
from io import BytesIO
from pathlib import Path
import json
import os
import urllib.request
import zipfile

REPO="tharunekam/math-work"
RUN=int(os.environ["GITHUB_RUN_ID"])
SOURCE=Path(__file__).resolve().parent
def gh(path, payload=None):
    body=None if payload is None else json.dumps(payload).encode()
    request=urllib.request.Request("https://api.github.com/repos/"+REPO+"/"+path,data=body,
        headers={"User-Agent":"W51-original-blobs","Accept":"application/vnd.github+json","Content-Type":"application/json"})
    request.add_unredirected_header("Authorization","Bearer "+os.environ["GH_TOKEN"])
    with urllib.request.urlopen(request,timeout=180) as response:
        return response.read()
def oid(raw):
    return sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
wanted=json.loads((SOURCE/"request.json").read_text())
candidates=[a for a in json.loads(gh(f"actions/runs/{RUN}/artifacts"))["artifacts"]
            if a["name"]=="w51-audited-originals-"+os.environ["GITHUB_SHA"]+"-"+os.environ["GITHUB_RUN_ATTEMPT"]]
assert len(candidates)==1
artifact=candidates[0]
raw=gh("actions/artifacts/"+str(artifact["id"])+"/zip")
assert "sha256:"+sha256(raw).hexdigest()==artifact["digest"]
with zipfile.ZipFile(BytesIO(raw)) as z:
    assert z.testzip() is None
    advertised=json.loads(z.read("objects.json"))
    assert set(advertised)<={str(e["run"]) for e in wanted} and advertised
    for e in wanted:
        run=str(e["run"])
        if run not in advertised:
            continue
        objects={}
        for name in ("original.zip","immutable-provenance.json","diagnostics.json"):
            data=z.read(run+"/"+name)
            if name=="original.zip":
                assert "sha256:"+sha256(data).hexdigest()==e["digest"] and len(data)==e["bytes"]
            elif name=="immutable-provenance.json":
                r=json.loads(data)
                assert r["source_commit"]==e["source"] and r["digest"]==e["digest"] and str(r["run"])==run
                assert r["job"]==e["job"] and r["artifact"]==e["artifact"]
            expected=oid(data)
            assert advertised[run][name]==expected
            answer=json.loads(gh("git/blobs",{"encoding":"base64","content":b64encode(data).decode()}))
            assert answer["sha"]==expected
            objects[name]=expected
        print("ORIGINAL_BLOBS",json.dumps({"run":e["run"],"source":e["source"],"objects":objects},sort_keys=True),flush=True)
