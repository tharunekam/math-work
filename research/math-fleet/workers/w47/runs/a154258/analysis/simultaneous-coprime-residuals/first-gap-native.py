"""Run and resume the exact bounded packing/hitting classification through the pinned Lean kernel."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


build, lean, verifier = map(lambda q: Path(q).resolve(), sys.argv[1:4])
groups=json.loads((build/"first-gap-order.json").read_text())
env=dict(os.environ)
env["LEAN_PATH"]=str(build)+":"+env.get("LEAN_PATH","")
version=subprocess.check_output([lean,"--version"],env=env,text=True).strip()
assert "4.33.1" in version and "819816b2e0a3" in version


def verify(unit):
    source=build/(unit+".lean")
    obj=build/(unit+".olean")
    receipt=build/(unit+".receipt.json")
    imports=build/(unit+".deps.json")
    deps={}
    for line in source.read_text().splitlines():
        words=line.split()
        if len(words)>=2 and words[-2]=="import" and (build/(words[-1]+".lean")).is_file():
            deps[words[-1]]=sha(build/(words[-1]+".olean"))
    if receipt.is_file() and obj.is_file() and imports.is_file():
        record=json.loads(receipt.read_text())
        if (record["exit"]==0 and record["sourceSHA256"]==sha(source) and record["oleanSHA256"]==sha(obj)
                and obj.read_bytes()[:5]==b"olean" and deps==json.loads(imports.read_text())):
            return
    for i in range(10):
        result=subprocess.run([sys.executable,verifier,build,unit,lean],env=env)
        if result.returncode==0:
            imports.write_text(json.dumps(deps,sort_keys=True)+"\n")
            return
        if result.returncode not in (247,-9):raise RuntimeError(unit)
        time.sleep(min(20,2+i))
    raise RuntimeError(unit+" killed repeatedly")


for unit in groups[0]:verify(unit)
for group in groups[1:3]:
    with open("/proc/meminfo") as m:
        available=int(next(l for l in m if l.startswith("MemAvailable:")).split()[1])
    with ThreadPoolExecutor(max_workers=2 if available>3600000 else 1) as pool:
        list(pool.map(verify,group))
verify(groups[-1])
