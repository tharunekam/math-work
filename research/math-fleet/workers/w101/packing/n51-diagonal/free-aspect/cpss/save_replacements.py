"""Create only missing exact research artifacts; preserve other workers' branch updates."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

for item in sorted(Path(sys.argv[1]).glob("*.json")):
    data = item.read_bytes()
    dest = "repos/tharunekam/math-work/contents/research/math-fleet/workers/w101/packing/n51-diagonal/free-aspect/cpss/catalogue-27/" + item.name
    branch = "research/math-fleet/w101"
    blob = hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
    body = json.dumps({"branch":branch,"message":"MO-314229: preserve bounded compound replacement inventory "+item.stem+"; 0 sorry [skip ci]","content":base64.b64encode(data).decode()})
    for retry in range(8):
        prior = subprocess.run(["gh","api",dest+"?ref="+branch,"--jq",".sha"],text=True,capture_output=True)
        if prior.returncode == 0:
            if prior.stdout.strip() != blob:
                raise ValueError("different existing file at "+item.name)
            break
        if "404" not in prior.stderr:
            if retry == 7: raise RuntimeError(prior.stderr)
            time.sleep(2+retry)
            continue
        request = subprocess.run(["gh","api","--method","PUT",dest,"--input","-","--jq",".content.sha"],input=body,text=True,capture_output=True)
        if request.returncode == 0 and request.stdout.strip() == blob: break
        time.sleep(2+retry)
    else:
        raise RuntimeError("could not create or reconcile "+item.name)
