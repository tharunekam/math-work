"""Check the exact common prefix before timing the original single-file graph verifier."""
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys
import time

root = Path.cwd()
work = Path(__file__).resolve().parent
inputs = json.loads((work / "inputs.json").read_bytes())
native = Path(os.environ["GRAPH_LEAN_BIN"])
lean, lake = native / "lean.exe", native / "lake.exe"
formal, result = root / "formal", root / "result"
source = (root / "canonical" / inputs["proof"]).read_bytes()
if sha256(source).hexdigest() != inputs["candidate"]:
    raise ValueError("unexpected complete candidate")
prefix, sep, _ = source.partition(b"namespace W402.LongestPath.Fixed.P03\n")
first, body = prefix.split(b"\n", 1)
if first != b"import " + inputs["target_module"].encode() or not sep:
    raise ValueError("unexpected archive boundary")
exports = [
    "W402.SparseRows.labels_eq", "W402.LongestPath.Fixed.fromBoard_row",
    "W402.ByteDegree.weight_eq_card",
    "W402.PathChecks.scan_iff", "W402.PathChecks.scan_empty_mask",
    "W402.LongestPath.PackedBoard.rowBits_mem", "W402.LongestPath.PackedBoard.embedding_of_positive",
    "W402.LongestPath.PackedBoard.real_included", "W402.EndpointMasks.sweepRowsAll_eq",
    "W402.LongestPath.PackedBoard.fastChildren_eq", "W402.LongestPath.Fixed.not_real_of_visit",
    "W402.LongestPath.Fixed.bounded_two_defects_of_wire"
]
module = result / "GuardedPathHelpers.lean"
module.write_bytes(body + b"\n" + b"".join(b"#print axioms " + k.encode() + b"\n" for k in exports))
loader = root / "native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"
api = runpy.run_path(str(loader))
os.environ["PATH"] = str(native) + os.pathsep + os.environ["PATH"]
args = [str(lake), "env", str(lean), "-j1", "-DwarningAsError=true", str(module)]
start = time.monotonic()
proc = subprocess.run(args, cwd=formal, capture_output=True, timeout=900)
elapsed = time.monotonic() - start
(result / "GuardedPathHelpers.stdout").write_bytes(proc.stdout)
(result / "GuardedPathHelpers.stderr").write_bytes(proc.stderr)
print(proc.stdout.decode(errors="replace"), proc.stderr.decode(errors="replace"), flush=True)
record = {"command": args, "cwd": str(formal), "worker_commit": os.environ["GITHUB_SHA"],
          "source_sha256": inputs["candidate"], "module_sha256": sha256(module.read_bytes()).hexdigest(),
          "lean": subprocess.check_output([lean, "--version"], text=True).strip(),
          "mathlib": inputs["mathlib"], "exit_code": proc.returncode, "seconds": elapsed}
if proc.returncode == 0 and not proc.stderr:
    record["axioms"] = {k: api["axioms"](proc.stdout.decode(), k) for k in exports}
    record["passed"] = True
else:
    record["passed"] = False
(result / "GuardedPathHelpers.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record), flush=True)
sys.exit(0 if record["passed"] else 1)
