"""Commit byte-validated original evidence only, tolerating concurrent worker commits."""
import base64
import json
import os
from pathlib import Path
import subprocess
import time

def api(path, body=None, method="POST"):
    args=["gh","api","repos/tharunekam/math-work/"+path]
    data=None
    if body is not None:
        args+=["--method",method,"--input","-"]
        data=json.dumps(body).encode()
    return json.loads(subprocess.check_output(args,input=data))

branch="research/math-fleet/w113"
root=Path(os.environ["RUNNER_TEMP"])/"readback-output"
worker=Path("research/math-fleet/workers/w113/checks")
primary=root/worker/"original-ray-minimum/47545933837"
assert (primary/"original-readback.json").is_file()
files=sorted(p for p in primary.iterdir() if p.is_file())
if (primary/"physical-readback.json").is_file():
    files+=sorted((root/worker/"physical-originals").glob("C00-lane*"))
entries=[]
for f in files:
    row={"path":f.relative_to(root).as_posix(),"mode":"100644","type":"blob"}
    if f.suffix==".zip":
        row["sha"]=api("git/blobs",{"content":base64.b64encode(f.read_bytes()).decode(),"encoding":"base64"})["sha"]
    else:
        row["content"]=f.read_text()
    entries.append(row)
for attempt in range(8):
    previous=api("git/ref/heads/"+branch)["object"]["sha"]
    parent=api("git/commits/"+previous)
    tree=api("git/trees",{"base_tree":parent["tree"]["sha"],"tree":entries})["sha"]
    if tree==parent["tree"]["sha"]:
        print("Identical original evidence already on branch at",previous)
        break
    commit=api("git/commits",{"message":"Erdős 128 Vega13: preserve the original 481 proof objects, compiler diagnostics and newly verified physical checker ZIPs","tree":tree,"parents":[previous]})["sha"]
    try:
        api("git/refs/heads/"+branch,{"sha":commit,"force":False},"PATCH")
        print("Verified original evidence commit",commit,flush=True)
        break
    except subprocess.CalledProcessError:
        if api("git/ref/heads/"+branch)["object"]["sha"]==previous:raise
        time.sleep(2)
else:
    raise RuntimeError("Research branch kept changing; the original receipt artifact is retained.")
