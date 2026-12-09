"""Compile the six original dependencies, then replay the new Euler cap in two kernels."""
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import time

checkout = Path.cwd().resolve()
here = Path(__file__).resolve().parent
out = checkout / "ambient-result"
out.mkdir(exist_ok=True)
modules = ["Repeated41ForestSplit","Repeated41ForestPartition","Repeated41ForestIntervals","Repeated41ForestGroups","Repeated41UniqueSupplier","Repeated41SectorCount"] + ["Repeated41SectorAmbient"]
git = lambda *args: subprocess.check_output(["git",*args], cwd=checkout, text=True).strip()
version = subprocess.check_output(["lean","--version"], text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version
receipt = {"status":"pending", "lean":version, "input_head":git("rev-parse","HEAD"), "modules":{}}
env = dict(os.environ, LEAN_PATH=str(out))

def record():
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")

for module in modules:
    src = (here if module == modules[-1] else checkout/"lemmas") / (module+".lean")
    if module != modules[-1]:
        old = git("rev-parse","e67aa9502c65dd0232cd5df62dabd24e4b8dccf4:lemmas/"+src.name)
        assert old == git("hash-object",str(src)), module
    shutil.copyfile(src, out/src.name)
    rec = {"path":str(src.relative_to(checkout)), "source_sha256":hashlib.sha256(src.read_bytes()).hexdigest(), "blob":git("hash-object",str(src)),"checks":[]}
    receipt["modules"][module] = rec
    record()
    cmds = [["lean","-j1","-M1150","-DElab.async=false","-DwarningAsError=true","-o",module+".olean",src.name]]
    if module == modules[-1]:
        cmds.append(["leanchecker",module])
    for cmd in cmds:
        start = time.monotonic()
        proc = subprocess.run(cmd,cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=120)
        rec["checks"].append({"argv":cmd,"exit":proc.returncode,"output":proc.stdout,"seconds":round(time.monotonic()-start,3)})
        print(module, cmd[0], proc.returncode,proc.stdout,flush=True)
        record()
        if proc.returncode:
            receipt["status"]="compiler_or_kernel_failure"
            record()
            sys.exit(1)
    rec["olean_sha256"]=hashlib.sha256((out/(module+".olean")).read_bytes()).hexdigest()
g=receipt["modules"][modules[-1]]["checks"][0]["output"]
for target in ("joint_euler","joint_rational_cap","unanchored_rational_cap"):
    line = next(x for x in g.splitlines() if x.startswith("\'Repeated41SectorAmbient."+target+"\' "))
    ax = re.fullmatch(r".*depends on axioms: \[(.*)\]",line)
    assert ("does not depend on any axioms" in line) or (ax and set(ax[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}), line
receipt["status"]="accepted"
record()
