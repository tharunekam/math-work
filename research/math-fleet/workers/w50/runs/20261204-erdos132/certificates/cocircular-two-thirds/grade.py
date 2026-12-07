from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

root = Path.cwd()
evidence = (root.parent / "evidence").resolve()
source = evidence / "research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/cocircular-two-thirds"
env = os.environ.copy()
env["LEAN_PATH"] = str(root) + os.pathsep + env.get("LEAN_PATH", "")
print("SOURCE COMMIT", subprocess.check_output(["git", "-C", str(evidence), "rev-parse", "HEAD"], text=True).strip(), flush=True)
print("LEAN", subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
allowed = {"propext", "Quot.sound", "Classical.choice"}
failures = set()
files = ["CircleSpokeTable", "CircleMajority", "CirclePortfolio", "CircleSlope", "CircleGrid", "CircleCalculus", "CircleHalfSlope", "CircleGapCount", "CircleGridWalk", "CircleInnerWalk", "CircleHalfPeriod", "CircleAngularCut", "CirclePhase"]
files.extend(f"CircleSpokeRows{i:02d}" for i in range(13))
files.append("CircleSpokeBank")
for name in files:
    file = name + ".lean"
    text = (source / file).read_text()
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", text):
        raise ValueError(f"Forbidden declaration in {file}")
    if name.startswith("CircleSpokeRows") and "CircleSpokeTable" in failures:
        print("BLOCKED", name, "by CircleSpokeTable", flush=True)
        failures.add(name)
        continue
    if name == "CircleSpokeBank" and any(v.startswith("CircleSpokeRows") for v in failures):
        print("BLOCKED", name, "by row failure", flush=True)
        failures.add(name)
        continue
    shutil.copyfile(source / file, root / file)
    print("SOURCE", file, hashlib.sha256((root / file).read_bytes()).hexdigest(), flush=True)
    cmd = ["lean", "--wfail", "-j1", "-s", "65536", "-o", name+".olean", file]
    print("COMMAND", " ".join(cmd), flush=True)
    run = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    output = run.stdout.decode("utf-8", "replace")
    print(output, end="")
    print("EXIT", name, run.returncode, flush=True)
    groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
    pure = output.count("does not depend on any axioms")
    reports = len(groups) + pure
    if run.returncode or "sorryAx" in output or reports != text.count("#print axioms"):
        failures.add(name)
    for group in groups:
        if any(a.strip() not in allowed for a in group.split(",") if a.strip()):
            failures.add(name)
print("FAILED/BLOCKED", sorted(failures), flush=True)
sys.exit(bool(failures))
