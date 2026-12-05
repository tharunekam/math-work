"""Check W383 research theorems against the independently pinned single-seed orbit."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess

root = Path.cwd()
formal = root / "formal"
evidence = root / "evidence" / os.environ["BRIDGE"]
results = root / "results"
counts = {"DiscrepancyCore.lean":3, "ActualRule30.lean":3, "ConeTransport.lean":3, "Perimeter.lean":1, "PeriodicObstruction.lean":4}
sources = list(counts)
allowed = {"propext", "Classical.choice", "Quot.sound"}
runs = []
def run(args, name, cwd=formal):
    with (results / name).open("wb") as log:
        status = subprocess.run(args, cwd=cwd, stdout=log, stderr=subprocess.STDOUT).returncode
    data = (results / name).read_text(errors="replace")
    if status:
        print(data[-20000:], flush=True)
        raise SystemExit(status)
    return data
for name in sources:
    shutil.copy2(evidence / name, formal / name)
    shutil.copy2(evidence / name, results / name)
run(["lake", "build", "FormalConjectures.Other.Rule30"], "build-registered-orbit.log")
for name in sources:
    opts = ["-j1", "-DwarningAsError=true"]
    if name in ["DiscrepancyCore.lean", "ActualRule30.lean"]:
        opts += ["-o", ".lake/build/lib/lean/" + name.replace(".lean", ".olean")]
    args = ["lake", "env", "lean", *opts, name]
    out = run(args, name + ".log")
    print(out, flush=True)
    lines = [line for line in out.splitlines() if "depends on axioms" in line or "does not depend on any axioms" in line]
    assert len(lines) == counts[name], lines
    for line in lines:
        axioms = re.findall(r"\[(.*?)\]", line)
        assert all(set(match.split(", ")) <= allowed for match in axioms), line
    assert "error:" not in out and "warning:" not in out
    runs.append({"file":name,"sha256":hashlib.sha256((formal/name).read_bytes()).hexdigest(),"args":args,"exit":0,"stdout":out})
(results / "receipt.json").write_text(json.dumps({"scope":"Finite spatial balance, cone specialization, perimeter estimate, and period-four obstruction; the full infinite single-seed density remains open","commit":os.environ["GITHUB_SHA"],"canonical":os.environ["CANONICAL"],"fc":os.environ["FORMAL"],"lean":(results/"lean-version.txt").read_text().strip(),"checks":runs},indent=2)+"\n")
