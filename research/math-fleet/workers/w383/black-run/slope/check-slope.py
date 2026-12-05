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
counts = {"PackedOrbit.lean":4,"WhiteProfile.lean":4,"WhiteGap.lean":4,"EdgeMarkers.lean":4,"SeedWhite18.lean":2,"SeedBlack22.lean":3,"PairSeparation.lean":1,"SeedPairSeparation.lean":4,"PeriodicPatch.lean":3,"SettledRun.lean":2,"TwoJumpMarks.lean":2,"LeftClocks.lean":4,"LeftSpacing.lean":2,"ClockExtension.lean":6,"PrefixBound.lean":3,"PrefixClocks.lean":1,"AdaptiveClocks.lean":2,"ClockSpacing.lean":3,"ClockGeometry.lean":5,"BlackHealing.lean":2,"BlackSlopeGeometry.lean":3,"BlackSlopeAdaptive.lean":3,"RegisteredBlackSlope.lean":2}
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
    src = evidence / "white-run" / name
    if not src.is_file():
        src = evidence / "left-edge" / name
    if not src.is_file():
        src = evidence / "black-run" / "slope" / name
    shutil.copy2(src, formal / name)
    shutil.copy2(src, results / name)
run(["lake", "build", "FormalConjectures.Other.Rule30"], "build-registered-orbit.log")
for name in sources:
    opts = ["-j1", "-DwarningAsError=true"]
    if name != "RegisteredBlackSlope.lean":
        opts += ["-o", ".lake/build/lib/lean/" + name.replace(".lean", ".olean")]
    args = ["lake", "env", "lean", *opts, name]
    out = run(args, name + ".log")
    print(out, flush=True)
    lines = [line for line in out.splitlines() if "depends on axioms" in line or "does not depend on any axioms" in line]
    expected = re.findall(r"^#print axioms (\S+)",(formal / name).read_text(),re.M)
    assert [line.split(chr(39))[1] for line in lines] == expected, lines
    assert len(lines) == counts[name], lines
    for line in lines:
        axioms = re.findall(r"\[(.*?)\]", line)
        assert all(set(match.split(", ")) <= allowed for match in axioms), line
    assert "error:" not in out and "warning:" not in out
    runs.append({"file":name,"sha256":hashlib.sha256((formal/name).read_bytes()).hexdigest(),"args":args,"exit":0,"stdout":out})
(results / "receipt.json").write_text(json.dumps({"scope":"Logarithmic deficit below the three-fifths slope for registered black center runs. The infinite density problem remains open.","commit":os.environ["GITHUB_SHA"],"canonical":os.environ["CANONICAL"],"fc":os.environ["FORMAL"],"lean":(results/"lean-version.txt").read_text().strip(),"checks":runs},indent=2)+"\n")
