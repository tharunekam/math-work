"""Rebuild the divisor-sieve proof and replay each module in the pinned Lean kernel."""
from pathlib import Path
import tempfile
import subprocess
import shutil
import os
import json
import hashlib
import re
import sys

packet = Path(__file__).resolve().parent
root = packet.parents[2]
modules = [
    "DensityResidueCount", "DensityFloorSum", "DensityForbiddenPrime", "DensityPeriodic",
    "DensityProduct", "DensityGrowth", "DensityTotientBound", "DensityAdmissible",
    "DensityCover", "DensityStages", "BinaryOddDivisorClasses",
]
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()

def checked(command, directory, env):
    p = subprocess.run(command, cwd=directory, env=env, capture_output=True, text=True)
    if p.returncode or p.stderr:
        raise RuntimeError(f"{command} exited {p.returncode}\n{p.stdout}{p.stderr}")
    return {"argv": command, "exit": p.returncode, "stdout": p.stdout, "stderr": p.stderr}

with tempfile.TemporaryDirectory() as tmp:
    build = Path(tmp)
    env = dict(os.environ, LEAN_PATH=str(build), LEAN_NUM_THREADS="1")
    version = checked(["lean", "--version"], build, env)
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version["stdout"]:
        raise ValueError("Use leanprover/lean4:v4.33.1")
    report = dict(session="sess-20261208-0624-a091", toolchain=version, modules=[])
    for name in modules:
        source = (root / "lemmas" if name == modules[-1] else packet) / (name+".lean")
        shutil.copyfile(source, build / source.name)
        made = checked(["lean", "-j1", "-DwarningAsError=true", "-o", name+".olean", source.name], build, env)
        for row in made["stdout"].splitlines():
            groups = re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]", row)
            if groups is None or set(groups[1].split(", ")) - {"propext","Quot.sound","Classical.choice"}:
                raise ValueError("Unexpected compiler or axiom output: " + row)
        print("Checked " + name, file=sys.stderr, flush=True)
        replay = checked(["leanchecker", "-v", name], build, env)
        report["modules"].append(dict(source=str(source.relative_to(root)), sha256=digest(source),
             compile=made, kernel=replay, object_sha256=digest(build / (name+".olean"))))
print(json.dumps(report, indent=2))
