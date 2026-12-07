"""Generate the five-active-variable kernel, then audit its numeric and Euclidean endpoints."""
from pathlib import Path
from tempfile import mkdtemp
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys


ws = Path(os.environ["GITHUB_WORKSPACE"])
packet = Path("research/math-fleet/workers/w50/runs/20261204-erdos132")
evidence = ws / "evidence" / packet
older = ws / "geometry" / packet
templates = ws / "templates" / packet / "certificates/five-colour/packed-checker"
sys.path.insert(0, str(templates))
from generate_arity import generate


out = ws / "six-packing-result"
out.mkdir(exist_ok=True)
generated = out / "generated"
weights = {str(row["degree"]): row["weights"] for row in
           json.loads((evidence / "certificates/six-colour-packing/weights.json").read_text())}
indices = generate(templates, generated, "Six", weights)
assert [indices[str(d)]["distinct_indices"] for d in (3,4,5)] == [56,126,252]
assert [indices[str(d)]["maximum_index"] for d in (3,4,5)] == [135,400,1000]
sources = {}
for directory in [older / "finite", evidence / "finite", templates,
                  evidence / "certificates/six-colour-packing", generated]:
    for path in sorted(directory.glob("*.lean")):
        sources[path.stem] = path
numeric_targets = ["SixPackedPilot" + str(d) for d in (3,4,5)]
physical_targets = ["SixPackedPilotGeometry" + str(d) for d in (3,4,5)]
source_targets = ["SixIndices", "SixEvaluationCore", "SixCaseCore", *numeric_targets,
                  "PackedDigits", "SparsePacked", "SixExpansion", "SixSound", "SixPhysical", *physical_targets]
dependency = {}
mathlib = set()


def visit(module):
    if module in dependency:
        return
    text = sources[module].read_text()
    imports = re.findall(r"^(?:public )?(?:meta )?import ([\w.]+)", text, re.M)
    mathlib.update(name for name in imports if name.startswith("Mathlib"))
    dependency[module] = [name for name in imports if name in sources]
    for name in dependency[module]:
        visit(name)


for name in source_targets:
    visit(name)
if sys.argv[1] == "cache":
    subprocess.run(["lake","exe","cache","get",*sorted(mathlib)],check=True)
    assert subprocess.check_output(["git","-C",".lake/packages/mathlib","rev-parse","HEAD"],text=True).strip() == "0df444a360eaa60ab8c11dca51a86af692955474"
    raise SystemExit(0)

build = Path(mkdtemp(dir=os.environ["RUNNER_TEMP"]))
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join([str(build), *(str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p)])
version = subprocess.check_output(["lean","--version"],text=True).strip()
assert "4.33.1" in version
results = {}


def grade(module):
    if module in results:
        return results[module]["passed"]
    blocked = [name for name in dependency[module] if not grade(name)]
    source = sources[module]
    target = build / (module + ".lean")
    shutil.copyfile(source, target)
    cmd = ["lean","-j1","-o",module+".olean",target.name]
    if blocked:
        code, stdout = 125, "Blocked by "+repr(blocked)
    else:
        process = subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        code, stdout = process.returncode, process.stdout.decode("utf-8",errors="replace")
    axioms = {name: [a.strip() for a in used.split(",") if a.strip()]
              for name,used in re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",stdout,re.M)}
    axioms.update({name: [] for name in re.findall(r"^'([^']+)' does not depend on any axioms",stdout,re.M)})
    printed = re.findall(r"^#print axioms ([\w.]+)",source.read_text(), re.M)
    passed = code == 0 and all(set(v) <= {"propext","Classical.choice","Quot.sound"} for v in axioms.values())
    passed = passed and "sorryAx" not in stdout and "uses 'sorry'" not in stdout
    passed = passed and all(any(n == dec or n.endswith("." + dec) for n in axioms) for dec in printed)
    results[module] = dict(passed=bool(passed), exit=code, command=cmd, source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(), axioms=axioms)
    (out / (module + ".log")).write_text(stdout)
    print(module,code,len(axioms),flush=True)
    if not passed:
        print(stdout[-6500:],flush=True)
    (out/"receipt.json").write_text(json.dumps(dict(lean=version, head=os.environ["GITHUB_SHA"],
        arity_generator="22c52c4e81fa2ee8d9d274592e7e44dbfd296e43", indices=indices, modules=results),indent=2))
    return passed


checks = [grade(name) for name in source_targets]
assert sum(len(results[group]["axioms"]) for group in numeric_targets) == 21
assert sum(name.split(".")[-1].startswith("forbidden") for group in physical_targets
           for name in results[group]["axioms"]) == 21
raise SystemExit(0 if all(checks) else 1)
