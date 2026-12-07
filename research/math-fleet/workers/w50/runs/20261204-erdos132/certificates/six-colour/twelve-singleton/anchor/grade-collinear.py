"""Generate all exact normalized anchor signatures and grade them using stock Lean."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from threading import Lock

workspace=Path(os.environ["GITHUB_WORKSPACE"])
packet=Path("research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/six-colour/twelve-singleton/anchor")
sources=workspace/"evidence"/packet
out=workspace/"anchor-results"
build=Path(os.environ["RUNNER_TEMP"])/"signed-anchor-build"
for directory in (build,out):
    directory.mkdir(parents=True,exist_ok=True)
raw=subprocess.check_output(["node",str(sources/"classify-collinear-anchors.mjs")])
stored=json.loads((sources/"exact-collinear-anchors.json").read_text())
assert json.loads(raw)==stored
(out/"independent-signed-classification.json").write_bytes(raw)
for shape in ("four","five"):
    subprocess.run([sys.executable,str(sources/f"emit-collinear-{shape}-anchor.py"),str(build)],check=True)
shutil.copyfile(sources/"CollinearFourAnchorCap.lean",build/"CollinearFourAnchorCap.lean")
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "4.33.1" in version
def sha(directory):
    return subprocess.check_output(["git","-C",str(directory),"rev-parse","HEAD"],text=True).strip()
formal=sha(workspace/"formal")
mathlib=sha(workspace/"formal/.lake/packages/mathlib")
assert formal=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert mathlib=="0df444a360eaa60ab8c11dca51a86af692955474"
env=dict(os.environ)
srcpaths=[str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
env["LEAN_PATH"]=os.pathsep.join([str(build)]+srcpaths)
receipt={"evidence":sha(workspace/"evidence"),"formal":formal,"mathlib":mathlib,
         "version":version,"generated":{"four":625,"five":625},"modules":{}}
lock=Lock()
def check(name):
    body=(build/(name+".lean")).read_text()
    if re.search(r"\b(sorry|admit|sorryAx|native_decide)\b|^axiom\s",body,re.M):
        raise ValueError("unexpected proof placeholder or unapproved declaration in "+name)
    cmd=["lean","-j1","-o",name+".olean",name+".lean"]
    p=subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    stdout=p.stdout.decode(errors="replace")
    with lock:
        print(name,"exit",p.returncode,stdout,flush=True)
        (out/(name+".log")).write_bytes(p.stdout)
        shutil.copyfile(build/(name+".lean"),out/(name+".lean"))
        wanted=set(re.findall(r"^#print axioms ([\w.]+)",body,re.M))
        audits={n:[v.strip() for v in entries.split(",") if v.strip()] for n,entries in
          re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",stdout,re.M)}
        audits.update((n,[]) for n in re.findall(r"^'([^']+)' does not depend on any axioms",stdout,re.M))
        good=p.returncode==0 and wanted==set(audits) and all(
             set(values)<={"propext","Quot.sound","Classical.choice"} for values in audits.values())
        receipt["modules"][name]={"source_sha256":hashlib.sha256(body.encode()).hexdigest(),
                                  "command":cmd,"exit":p.returncode,"passed":good,"axioms":audits}
        (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
        return good
roots=["CollinearFourAnchor","CollinearFiveAnchor"]
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
    base=list(pool.map(check,[r+"Base" for r in roots]))
    pages=[r+str(a)+str(b) for r,k in zip(roots,base) if k for a in range(5) for b in range(5)]
    direct=dict(zip(pages,pool.map(check,pages)))
    end=[r for r,k in zip(roots,base) if k and all(direct[r+str(a)+str(b)] for a in range(5) for b in range(5))]
    ends=dict(zip(end,pool.map(check,end)))
cap=ends.get(roots[0],False) and check("CollinearFourAnchorCap")
if not (all(base) and len(direct)==50 and all(direct.values()) and len(ends)==2 and all(ends.values()) and cap):
    raise SystemExit(1)
