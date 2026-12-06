"""Replay the complete finite interval proof on the pinned Lean environment."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

import render

checkout, formal, predecessor, result = (Path(p).resolve() for p in sys.argv[1:])
worker = checkout / "research/math-fleet/workers/w866"
family = worker / "envelope"
lower = predecessor / "research/math-fleet/workers/w91/runs/20261205-erdos30/lower"
output = result / "oleans"
output.mkdir(exist_ok=True, parents=True)
def digest(data):
    return hashlib.sha256(data).hexdigest()

def git(path, *cmd):
    return subprocess.check_output(["git", "-C", str(path), *cmd],text=True).strip()

lean = shutil.which("lean")
version = subprocess.check_output([lean, "--version"],text=True).strip()
pins = {"mathlib":git(formal/".lake/packages/mathlib","rev-parse","HEAD"),
        "formal":git(formal,"rev-parse","HEAD"), "predecessor":git(predecessor,"rev-parse","HEAD")}
assert pins == {"mathlib":"0df444a360eaa60ab8c11dca51a86af692955474",
                "formal":"9097e2f90e66d2f6244209cb1c07f7120d17ec53",
                "predecessor":"efc9ee8a0ed9a62b872e402a3a81a144dfc70920"}
assert "4.33.1" in version, version
head=git(checkout,"rev-parse","HEAD")
assert head==os.environ["GITHUB_SHA"]
receipt={"source":head,"pins":pins,"lean":version,"run":os.environ["GITHUB_RUN_ID"],
         "theorem":"W866.RulerEnvelope.five_above_sqrt","status":"running","steps":[]}
rp=result/"kernel-receipt.json"
def persist():
    rp.write_text(json.dumps(receipt,indent=2)+"\n")
persist()
env=dict(os.environ)
roots=[output,formal/".lake/build/lib/lean"]+[p/".lake/build/lib/lean" for p in sorted((formal/".lake/packages").iterdir()) if p.is_dir()]
env.update(LEAN_PATH=os.pathsep.join(map(str,roots)), LEAN_NUM_THREADS="1")
def checked(label,cmd,src=None):
    start=time.monotonic()
    meta={"step":label,"command":list(map(str,cmd))}
    if src:
        meta.update(source_sha256=digest(src.read_bytes()), git_blob=git(src.parent,"hash-object",str(src)))
    with (result/(label+".log")).open("w") as log:
        proc=subprocess.run(cmd,env=env,stdout=log,stderr=subprocess.STDOUT)
    data=(result/(label+".log")).read_text()
    print("+"," ".join(map(str,cmd)),flush=True)
    if data: print(data,end="",flush=True)
    meta.update(exit=proc.returncode,stdout=data,seconds=round(time.monotonic()-start,3))
    receipt["steps"].append(meta)
    persist()
    if proc.returncode or re.search(r"(?:warning|error):", data, re.I):
        receipt["status"]="failed"
        persist()
        raise SystemExit("Failed in "+label)
    return data
native=checked("integer-replay",["node",family/"verify_profile.mjs",lower/"fifth-phases-65536.txt",family/"profile-cubics.csv",family/"rulers.csv"])
assert json.loads(native)==json.loads((family/"profile-receipt.json").read_bytes())
generated=render.render(family,lower)
source=family/"lean"
hashes=json.loads((source/"sha256.json").read_text())
assert set(generated)==set(hashes)=={p.stem for p in source.glob("*.lean")}
for name,contents in generated.items():
    assert (source/(name+".lean")).read_bytes()==contents.encode(),name
    assert digest(contents.encode())==hashes[name],name
prior=lower/"prime-row-stress"
modules=[prior/"SortedSidonCertificate.lean",prior/"RowSidonCertificate.lean",
         worker/"rulers/CropBounds.lean",family/"EnvelopeBounds.lean"]
modules.extend(source/(name+".lean") for name in generated)
for path in modules:
    name=path.stem
    command=[lean,"-j1","-M6144","--root="+str(path.parent),"-o",str(output/(name+".olean")),str(path)]
    logs=checked(name,command,path)
    receipt["steps"][-1]["olean_sha256"]=digest((output/(name+".olean")).read_bytes())
    if name=="EnvelopeVerified":
        claims=["four_above_sqrt","five_above_except","five_above_sqrt"]
        audited={}
        for theorem in claims:
            full="W866.RulerEnvelope."+theorem
            match=re.search(r"'"+re.escape(full)+r"' depends on axioms:\s*\[([^\]]*)\]",logs,re.S)
            assert match,(full,logs)
            axioms=sorted(a.strip() for a in match[1].split(",") if a.strip())
            assert set(axioms)<={"propext","Quot.sound","Classical.choice"},axioms
            audited[full]=axioms
        receipt["axioms"]=audited
    persist()
assert len(modules)==4+len(hashes)
receipt["status"]="passed"
persist()
print("Verified",receipt["theorem"],"with",len(modules),"pinned Lean invocations.")
