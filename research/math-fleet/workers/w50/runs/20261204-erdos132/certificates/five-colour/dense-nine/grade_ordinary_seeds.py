"""Verify every input, declaration, and permitted axiom for the selected ordinary roots."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

base=Path(sys.argv[1]).resolve()
selection=int(sys.argv[2])
batch=[
    [5359,5364,5370,5373],
    [5420,5445,5453],
    [5471],
    [5483],
][selection]
manifest=json.loads((base/"ordinary-seed-manifest.json").read_text())
modules=["DenseProjection","DenseOrbit"]+["DenseTable"+str(i) for i in range(15)]
modules+=["DenseAllSix","OrdinarySeedCore"]
for r in manifest:
    if r["root"] in batch:
        modules+=[r["data"]]+[p["module"] for p in r["pages"]]+[r["aggregate"]]
lean=shutil.which("lean")
version=subprocess.check_output([lean,"--version"],text=True).strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
env=dict(os.environ,LEAN_PATH=str(base)+os.pathsep+os.environ.get("LEAN_PATH",""))
receipt={"compiler":version,"roots":batch,"modules":[]}
for module in modules:
    path=base/(module+".lean")
    source=path.read_text(encoding="utf-8")
    assert not re.search(r"\b(axiom|sorry|admit|unsafe|native_decide)\b",source)
    olean=base/(module+".olean")
    command=[lean,"-j1","-o",olean.name,path.name]
    print("+"," ".join(command),flush=True)
    start=time.monotonic()
    p=subprocess.run(command,cwd=base,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding="utf-8")
    duration=time.monotonic()-start
    print(p.stdout,flush=True)
    (base/(module+".log")).write_text(p.stdout,encoding="utf-8")
    p.check_returncode()
    for target in re.findall(r"^#print axioms (\S+)",source,re.M):
        assert re.search(r"'"+re.escape(target)+r"' (depends on axioms:|does not depend on any axioms)",p.stdout)
    for axes in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",p.stdout):
        assert set(axes.split(", "))<={"propext","Quot.sound","Classical.choice"}
    receipt["modules"].append({"module":module,"source_sha256":hashlib.sha256(path.read_bytes()).hexdigest(),
                               "object_sha256":hashlib.sha256(olean.read_bytes()).hexdigest(),"seconds":round(duration,3),
                               "command":command,"exit":p.returncode,"stdout":p.stdout})
    (base/"ordinary-ternary-grade.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
