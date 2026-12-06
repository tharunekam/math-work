"""Compose the verified density theorem with count-preserving origin normalization."""
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
original = Path(sys.argv[1]).resolve()
collection = Path(sys.argv[2]).resolve()
source = "94590ed649c6422c851c0c0df73d239cf5d10e14"
assert subprocess.check_output(["git", "-C", str(original), "rev-parse", "HEAD"], text=True).strip() == source
worker = original / "research/math-fleet/workers/w382"
sys.path.insert(0, str(worker / "segments"))
sys.path.insert(0, str(worker / "search"))
spec = importlib.util.spec_from_file_location("original_kernel_composer", worker / "segments/hosted.py")
checked = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checked)
final = collection / "complete"
completed = json.loads((final / "complete44.receipt.json").read_bytes())
assert completed["exit_status"] == 0 and completed["unconditional_upper"] == 44
shutil.copyfile(HERE.parent / "census/NormalizeOrigin.lean", final / "NormalizeOrigin.lean")
shutil.copyfile(HERE / "OriginCases.lean", final / "OriginCases.lean")
for module in ("NormalizeOrigin", "OriginCases"):
    checked.kernel(final, module)
namespace = "Erdos142Interval90."
exports = [
    ("NormalizeOrigin", namespace + "OriginNormalization." + name)
    for name in ("shifted_free", "normalize", "upper_of_origin_cases")
]
exports += [
    ("OriginCases", namespace + "CertifiedContiguous." + name)
    for name in ("upper40_of_origin_cases", "upper40_iff_origin_cases")
]
axioms = checked.audit(final, "AuditOriginCases", exports)
receipt = {
    "worker": os.environ["GITHUB_SHA"],
    "compiler": completed["compiler"],
    "resolution_source": source,
    "unconditional_upper": 44,
    "remaining_populations": [21, 22],
    "required_origin_bit": True,
    "axioms": axioms,
    "exit_status": 0,
    "exact_upper40_kernel_verified": False,
}
(final / "origin-case-reduction.receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt, indent=2), flush=True)
