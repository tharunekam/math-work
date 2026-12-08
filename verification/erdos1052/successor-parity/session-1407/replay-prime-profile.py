"""Recheck the prime-row application using complete canonical Lean imports.

The formal-conjectures checkout must have the two stock-generated ancestor
objects available. Put the pinned Lean binaries on PATH, then run this script
with --formal <checkout> --output <new directory>. Use a --target to check a
single intermediate result. The default checks the full unitary application.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def git_head(path):
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()


args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--formal", required=True, type=Path)
args.add_argument("--output", required=True, type=Path)
args.add_argument("--target", default="UnitarySeedPrimeBudget",
                  choices=["UnitarySeedPrimeBudget", "SeedPrimeProfile", "SeedPrimeFactorRows",
                           "UnitarySuccessorParity", "ModThreeComponents", "SeedPrimeProfileBounds",
                           "SeedDistinctFactors"])
args = args.parse_args()
formal = args.formal.resolve()
here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(["git", "-C", str(here), "rev-parse", "--show-toplevel"],
                                    text=True).strip())
work = args.output.resolve()
work.mkdir(parents=True, exist_ok=False)
lake = formal / ".lake"
packages = lake / "packages"
build = lake / "build/lib/lean"
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise RuntimeError("Run with Lean 4.33.1 at the pinned compiler commit")
if git_head(formal) != "9097e2f90e66d2f6244209cb1c07f7120d17ec53":
    raise RuntimeError("The formal-conjectures commit differs from stock")
if git_head(packages / "mathlib") != "0df444a360eaa60ab8c11dca51a86af692955474":
    raise RuntimeError("The Mathlib commit differs from stock")
canonical = {"OMAReductions/R_Erdos1052_erdos_1052_R1": "10c01c7ff558c9e08596993653aaa0a764ad4189",
             "FormalConjectures/ErdosProblems/1052": "8bf54d338ce698892379cac20cec50c8daa6f5c0"}
report = {"lean": version, "math_work": git_head(repo), "target": args.target,
          "canonical": {}, "sources": {}, "steps": []}
for name, expected in canonical.items():
    source = formal / (name + ".lean")
    obj = build / (name + ".olean")
    if blob(source) != expected:
        raise RuntimeError(f"Unexpected canonical source for {name}")
    report["canonical"][name] = {"source_git_blob": expected, "olean_sha256": digest(obj)}
directories = [repo / "lemmas", here / "pending", repo / "verification/erdos1052/successor-parity",
               repo / "verification/erdos1052/level18-seed/stage2"]
env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(
    map(str, [work, build, *sorted(packages.glob("*/.lake/build/lib/lean"))])))
schedule = []
def visit(name):
    if name in schedule:
        return
    path = next((d / (name + ".lean") for d in directories if (d / (name + ".lean")).is_file()), None)
    if path is None:
        raise FileNotFoundError(f"Missing project module {name}")
    for dep in re.findall(r"(?m)^import\s+([\w.]+)", path.read_text(encoding="utf-8")):
        if dep.split(".")[0] not in {"Init", "Std", "Lean", "Mathlib", "Batteries",
                                    "OMAReductions", "FormalConjectures"}:
            visit(dep)
    report["sources"][name] = {"path": str(path.relative_to(repo)), "sha256": digest(path)}
    shutil.copyfile(path, work / (name + ".lean"))
    schedule.append(name)

def check(cmd):
    tic = time.monotonic()
    result = subprocess.run(cmd, cwd=work, env=env, capture_output=True, text=True)
    report["steps"].append({"command": cmd, "exit": result.returncode, "stdout": result.stdout,
                            "stderr": result.stderr, "seconds": round(time.monotonic() - tic, 2)})
    (work / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    result.check_returncode()

visit(args.target)
for name in schedule:
    check(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
           "-o", name + ".olean", name + ".lean"])
check(["leanchecker", args.target])
