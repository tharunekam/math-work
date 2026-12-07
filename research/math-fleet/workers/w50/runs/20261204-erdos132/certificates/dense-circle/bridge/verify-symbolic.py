from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

root = Path.cwd()
run = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
receipt = root / "majority-circle-symbolic-receipt"
receipt.mkdir(exist_ok=True)
manifest = {
  "CyclotomicSplitModel": [
    "certificates/dense-circle/cyclotomic/CyclotomicSplitModel.lean",
    5
  ],
  "SplitCircle": [
    "certificates/dense-circle/SplitCircle.lean",
    4
  ],
  "SplitCircleCenter": [
    "certificates/dense-circle/SplitCircleCenter.lean",
    4
  ],
  "SplitSpecialization": [
    "certificates/dense-circle/SplitSpecialization.lean",
    4
  ],
  "CyclotomicChordReflection": [
    "certificates/dense-circle/cyclotomic/CyclotomicChordReflection.lean",
    3
  ],
  "CyclotomicTrilateration": [
    "certificates/dense-circle/cyclotomic/CyclotomicTrilateration.lean",
    2
  ],
  "CyclotomicExceptionalResidues": [
    "certificates/dense-circle/cyclotomic/CyclotomicExceptionalResidues.lean",
    2
  ],
  "CyclotomicSplitCertificate": [
    "certificates/dense-circle/cyclotomic/CyclotomicSplitCertificate.lean",
    1
  ],
  "CyclotomicPhysicalSpokes": [
    "certificates/dense-circle/cyclotomic/CyclotomicPhysicalSpokes.lean",
    2
  ],
  "CyclotomicSpokeBudget": [
    "certificates/dense-circle/bridge/CyclotomicSpokeBudget.lean",
    2
  ],
  "CircleSpokeTable": [
    "certificates/cocircular-two-thirds/CircleSpokeTable.lean",
    3
  ],
  "CircleSpokeResidues": [
    "certificates/dense-circle/residue-row/CircleSpokeResidues.lean",
    6
  ],
  "CircleSpokeFieldHits": [
    "certificates/dense-circle/residue-row/CircleSpokeFieldHits.lean",
    5
  ],
  "CircleSpokeOrders": [
    "certificates/dense-circle/bridge/CircleSpokeOrders.lean",
    3
  ],
  "CircleSpokePhysicalRows": [
    "certificates/dense-circle/bridge/CircleSpokePhysicalRows.lean",
    3
  ],
  "CircleSpokeShift": [
    "certificates/dense-circle/bridge/CircleSpokeShift.lean",
    3
  ],
  "CircleSpokeGrid": [
    "certificates/dense-circle/bridge/CircleSpokeGrid.lean",
    3
  ],
  "CircleSpokeDenseCriterion": [
    "certificates/dense-circle/bridge/CircleSpokeDenseCriterion.lean",
    2
  ]
}
standard = {"propext", "Classical.choice", "Quot.sound"}
mode = sys.argv[1]
names = list(manifest)
work = (root / "mathlib") if mode != "pure" else receipt / "pure"
work.mkdir(exist_ok=True)
prefix = [] if mode == "pure" else ["lake", "env"]
version = subprocess.check_output(prefix + ["lean", "--version"], cwd=work, text=True).strip()
if "4.33.1" not in version:
    raise RuntimeError(version)
def gitref(repo):
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
mh = gitref(root/"mathlib")
if mh != "0df444a360eaa60ab8c11dca51a86af692955474":
    raise RuntimeError(mh)
results = []
for name in names:
    rel, required = manifest[name]
    src = root / "evidence" / run / rel
    raw = src.read_bytes()
    if re.search(rb"\b(?:sorry|admit|axiom|native_decide)\b", raw):
        raise RuntimeError(f"unapproved declaration or tactic in {src}")
    dst = work / (name+".lean")
    shutil.copyfile(src, dst)
    out = (receipt if mode=="pure" else work/".lake"/"build"/"lib"/"lean")/(name+".olean")
    out.parent.mkdir(parents=True, exist_ok=True)
    cmd = prefix + ["lean", "-j1", "-o", str(out), dst.name]
    p = subprocess.run(cmd, cwd=work, env=os.environ, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    stdout = p.stdout
    (receipt/(name+".log")).write_text(stdout)
    printed = [l for l in stdout.splitlines() if "depends on axioms:" in l or "does not depend on any axioms" in l]
    used = set()
    for line in printed:
        if "depends on axioms:" in line:
            m = re.search(r"\[([^\]]*)\]", line)
            if not m:
                raise RuntimeError(line)
            used.update(a.strip() for a in m[1].split(",") if a.strip())
    passed = p.returncode==0 and len(printed)==required and used <= standard
    results.append({"module":name,"source":str(run/rel),"sha256":hashlib.sha256(raw).hexdigest(),
        "command":cmd,"working_directory":str(work),"exit":p.returncode,"stdout":stdout,
        "printed_axiom_lists":printed,"axioms":sorted(used),"passed":passed})
    print(name,p.returncode,passed,flush=True)
    if not passed:
        print(stdout,flush=True)
doc={"lean":version,"evidence":gitref(root/"evidence"),"mathlib":mh,"results":results}
(receipt/(mode+".json")).write_text(json.dumps(doc,indent=2)+"\n")
if not all(row["passed"] for row in results):
    sys.exit(1)
