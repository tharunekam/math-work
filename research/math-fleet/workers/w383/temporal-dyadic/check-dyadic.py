"""Replay the exact registered discrepancy equivalence under the pinned comparator."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess

root = Path.cwd()
formal = root / "formal"
results = root / "results"
source = root / "evidence" / os.environ["BRIDGE"] / "temporal-dyadic"
registered = root / "canonical" / "reductions" / "Rule30.centerColumn_frequency_half.R1.lean"
shutil.copyfile(registered, formal / "W383Registered.lean")
allowed = {"propext", "Classical.choice", "Quot.sound"}
report = []
def check(args, path):
    with path.open("wb") as f:
        verdict = subprocess.run(args, cwd=formal, stdout=f, stderr=subprocess.STDOUT)
    stdout = path.read_text(errors="replace")
    print(stdout, flush=True)
    if verdict.returncode:
        raise SystemExit(verdict.returncode)
    return stdout

check(["lake", "build", "FormalConjectures.Other.Rule30"], results / "build.log")
for stem in ["W383Registered","DyadicAnd","DyadicBlocks","RegisteredDyadic","CubeBoundary","CubeDegree","RegisteredCube"]:
    filename = stem + ".lean"
    if stem != "W383Registered":
        shutil.copyfile(source / filename, formal / filename)
    local = formal / filename
    shutil.copyfile(local, results / filename)
    args = ["lake","env","lean","-j1","-DwarningAsError=true","-o",
            ".lake/build/lib/lean/" + stem + ".olean",filename]
    stdout = check(args, results / (stem + ".log"))
    if stem != "W383Registered":
        expect = re.findall(r"^#print axioms (\S+)\s*$", local.read_text(), re.M)
        actual = re.findall(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", stdout)
        assert expect and [n for n, _ in actual] == expect
        assert all(not a or set(a.split(", ")) <= allowed for _, a in actual)
    assert "error:" not in stdout and "warning:" not in stdout
    report.append({"file":filename,"sha256":hashlib.sha256(local.read_bytes()).hexdigest(),
                   "args":args,"exit":0,"stdout":stdout})
(results / "receipt.json").write_text(json.dumps({"scope":"Exact H2 equivalence to dyadic AND-block cancellation and implication from unsigned edge-degree concentration; analytic bounds open",
    "commit":os.environ["GITHUB_SHA"],"canonical":os.environ["CANONICAL"],
    "formal":os.environ["FORMAL"],"lean":(results/"lean-version.txt").read_text().strip(),"checks":report},indent=2)+"\n")
