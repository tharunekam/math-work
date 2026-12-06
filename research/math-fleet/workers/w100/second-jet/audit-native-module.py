"""Audit the output of a fresh Lean import for one auxiliary module."""
import hashlib
import json
import os
from pathlib import Path
import re
import sys

module, digest, *names = sys.argv[1:]
source = Path(module + ".lean").read_bytes()
assert hashlib.sha256(source).hexdigest() == digest
data = Path("../results", module + "-reimport.log").read_text(encoding="utf-8")
axioms = {}
for name in names:
    qualified = "EuclideanMidpointRigidity." + module + "." + name
    prefix = re.escape(qualified) + r"[\x27\x60]?\s+"
    match = re.search(prefix + r"depends on axioms:\s*\[([^\]]*)\]", data)
    if match:
        used = {item.strip() for item in match.group(1).split(",") if item.strip()}
    else:
        assert re.search(prefix + r"does not depend on any axioms", data), qualified
        used = set()
    assert used <= {"propext", "Classical.choice", "Quot.sound"}, (qualified, used)
    axioms[qualified] = sorted(used)
receipt = dict(module=module, source_sha256=digest, source_bytes=len(source),
               commit=os.environ["GITHUB_SHA"], run=os.environ["GITHUB_RUN_ID"],
               theorem_axioms=axioms, status="kernel accepted and reimported")
Path("../results", module + "-verification.json").write_text(
    json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
print(json.dumps(receipt))
