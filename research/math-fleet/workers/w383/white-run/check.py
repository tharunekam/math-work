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
counts = {"PackedOrbit.lean":4, "EdgeMarkers.lean":4, "WhiteProfile.lean":4, "WhiteGap.lean":4, "SeedWhite18.lean":2, "SeedBlack22.lean":3, "RegisteredWhiteGap.lean":5}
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
    if name != "RegisteredWhiteGap.lean":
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
(results / "receipt.json").write_text(json.dumps({"scope":"Finite center-white-run length for the registered single seed; the full infinite center density remains open","commit":os.environ["GITHUB_SHA"],"canonical":os.environ["CANONICAL"],"fc":os.environ["FORMAL"],"lean":(results/"lean-version.txt").read_text().strip(),"checks":runs},indent=2)+"\n")
