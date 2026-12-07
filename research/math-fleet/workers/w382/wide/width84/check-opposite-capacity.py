"""Check the two physical projections with the ordinary interval kernel and retain their dependencies."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
worker = here.parents[1]
build = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(worker / "extrema"))
from check import COMPILER, PIN, audit, kernel

sources = [worker / "lean/Parity.lean", worker / "census/sparse-midpoint/Sparse33Logic.lean",
           worker / "census/MaskCapacity.lean", here / "OppositeCapacity84.lean"]
for source in sources:
    shutil.copyfile(source, build / source.name)
    kernel(build, source.stem)
module = "OppositeCapacity84"
exports = ["Erdos142Interval90.Width84Opposite." + name
           for name in ("capacity_of_checked", "block", "opposite_upper")]
axioms = audit(build, "AuditOppositeCapacity84", [(module, name) for name in exports])
version = subprocess.check_output(["lean", "+" + PIN, "--version"], text=True).strip()
assert COMPILER in version and set(axioms) == set(exports)
result = {"worker": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"], "compiler": version,
          "source_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
          "command": (build / (module + ".command")).read_text(),
          "stdout": (build / (module + ".log")).read_text(), "exit_status": 0, "axioms": axioms,
          "status": "The table soundness premise is explicit in the generic physical theorem."}
(build / "opposite-capacity-proof.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
