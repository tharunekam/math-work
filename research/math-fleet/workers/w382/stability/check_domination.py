"""Compile and audit the fixed positive anchor in the original interval."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "extrema"))
from check import COMPILER, PIN, audit, kernel

prior = Path(sys.argv[1]).resolve()
build = Path(sys.argv[2]).resolve()
build.mkdir(parents=True, exist_ok=True)
original = prior / "IntervalSearch.lean"
data = original.read_bytes()
assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == "1bbbe429f44a6dda2b5e2012ffb5fef9845e069d"
shutil.copyfile(original, build / original.name)
shutil.copyfile(HERE / "WitnessDomination.lean", build / "WitnessDomination.lean")
version = subprocess.check_output(["lean", "+" + PIN, "--version"], text=True).strip()
assert COMPILER in version and "4.33.1" in version
for module in ["IntervalSearch", "WitnessDomination"]:
    kernel(build, module)
prefix = "Erdos142Interval90.WitnessStability."
names = ["containment", "anchor_upper", "witness_free", "witness_size", "anchor_attained"]
checked = audit(build, "WitnessAudit", [("WitnessDomination", prefix + n) for n in names])
report = dict(commit=os.environ["GITHUB_SHA"], prior="ea256c557a19175ef7970286c71faa34f7479641",
              kernel=version, command="python3 check_domination.py PRIOR BUILD", exit_status=0,
              occupied=25, excluded=50, upper=40, axioms=checked)
(build / "domination.receipt.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
