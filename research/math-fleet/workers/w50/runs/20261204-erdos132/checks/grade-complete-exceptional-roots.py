"""Grade physical exceptional-root lemmas against the pinned eleven-site decoder."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ws = Path(os.environ["GITHUB_WORKSPACE"])
work = Path.cwd()
run = Path("research/math-fleet/workers/w50/runs/20261204-erdos132/")
base = ws / "mainworker" / run
extra = ws / "evidence" / run
files = {}
for directory in (ws / "amalgam" / run / "certificates", base, extra / "finite", extra / "certificates/eleven-core/exceptional-lean"):
    for path in sorted(directory.rglob("*.lean")):
        if directory == base or "amalgam" in directory.parts:
            if directory == base and path.stem.startswith(("Field","Eleven")):
                files[path.stem] = path
            else:
                files.setdefault(path.stem, path)
        elif path.stem.startswith(("Exceptional","FieldExceptional","Reflected")):
            files[path.stem] = path
files["OMAStatements.S_erdos_132"] = ws / "oma/statements/erdos-132.lean"
targets = ["FieldExceptionalScoreEquiv","FieldExceptionalEncoding","FieldExceptionalSpokes","FieldExceptionalLeafGeometry","FieldExceptionalFrequency","FieldExceptionalThreeSpokes","FieldExceptionalNineBudget","ExceptionalTenTripleBudgets","FieldExceptionalPairTriple","FieldExceptionalSixJoin","ExceptionalAllMaximumRoots"]
deps = {}
mathlib = set()
def visit(name):
    if name in deps:
        return
    src = files[name].read_text()
    imps = re.findall(r"^(?:public )?(?:meta )?import ([\w.]+)",src,re.M)
    mathlib.update(i for i in imps if i.startswith("Mathlib"))
    deps[name] = [i for i in imps if i in files]
    for i in deps[name]:
        visit(i)
for name in targets:
    visit(name)
if sys.argv[1] == "cache":
    subprocess.run(["lake","exe","cache","get",*sorted(mathlib)],check=True)
    p = subprocess.check_output(["git","-C",".lake/packages/mathlib","rev-parse","HEAD"],text=True).strip()
    assert p == "0df444a360eaa60ab8c11dca51a86af692955474", p
    sys.exit()
out = ws / "eleven-physical"
out.mkdir(exist_ok=True)
env = os.environ.copy()
env["LEAN_PATH"] = str(work) + os.pathsep + env.get("LEAN_PATH","")
seen = {}
def grade(name):
    if name in seen:
        return seen[name]["pass"]
    blocked = [i for i in deps[name] if not grade(i)]
    path = files[name]
    local = Path(*name.split(".")).with_suffix(".lean")
    local.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(path,local)
    cmd = ["lean","-j1","-o",str(local.with_suffix(".olean")),str(local)]
    if blocked:
        rc, raw = 125, "Blocked by " + repr(blocked)
    else:
        r = subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        rc, raw = r.returncode, r.stdout.decode("utf-8",errors="replace")
    ax = {key:[s.strip() for s in axs.split(",") if s.strip()] for key,axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",raw)}
    ax.update({k:[] for k in re.findall(r"'([^']+)' does not depend on any axioms",raw)})
    ok = rc == 0 and all(set(xs) <= {"propext","Quot.sound","Classical.choice"} for xs in ax.values()) and (name == "OMAStatements.S_erdos_132" or ("sorryAx" not in raw and "uses 'sorry'" not in raw and "uses `sorry`" not in raw))
    print(name,rc,flush=True)
    if not ok:
        print(raw[-5000:],flush=True)
    (out / (name+".log")).write_text(raw)
    seen[name] = {"pass":ok,"exit":rc,"source":str(path.relative_to(ws)),"sha256":hashlib.sha256(path.read_bytes()).hexdigest(),"axioms":ax,"command":cmd}
    (out/"receipt.json").write_text(json.dumps({"lean":subprocess.check_output(["lean","--version"],text=True).strip(),"source":os.getenv("GITHUB_SHA"),"mainworker":"b337e3fe544fbeaac97a47b56c77ea55e43d67d1","modules":seen},indent=2))
    return ok
results=[grade(i) for i in targets]
sys.exit(0 if all(results) else 1)
