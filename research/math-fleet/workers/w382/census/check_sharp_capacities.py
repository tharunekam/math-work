"""Check sharpness at every width using the original verified interval capacities."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys

from accepted_capacities import restore_capacities
from native_project import configure

HERE = Path(__file__).resolve().parent
build, executable = (Path(p).resolve() for p in sys.argv[1:])
stock, compiler, _ = configure(build, build, executable)
accepted = restore_capacities(build, compiler)
reference = json.loads((HERE / "maxima-through-45.json").read_bytes())
assert accepted["capacities"] == reference["caps"]
words = [0] + [entry["attained"] for entry in reference["results"]]
for width, (word, target) in enumerate(zip(words, reference["caps"], strict=True)):
    assert 0 <= word < (1 << width) and word.bit_count() == target
    assert all(not (word & (word >> d) & (word >> (2*d)) & (word >> (3*d)))
               for d in range(1, (width+2)//3))
name = "ExactCapacities"
source = HERE / (name + ".lean")
shutil.copyfile(source, build / source.name)
stock.kernel(build, name)
exports = stock.audit(build, "AuditExactCapacities", [(name, "FourTermInterval.ExactCapacities." + item)
    for item in ("free_of_passes", "sharp", "upper_iff")])
record = {"source": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
          "original_upper_run": 47599167474, "original_upper_artifact": 15966876837,
          "compiler": compiler, "widths": list(range(46)), "witnesses": words,
          "capacities": reference["caps"], "axioms": exports, "exit_status": 0,
          "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
(build / "sharp-capacities.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps(record), flush=True)
