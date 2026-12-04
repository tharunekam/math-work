"""Bind the full signed lower bound to the frozen cell module and final finite-count suffix."""
from hashlib import sha256
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent
sources = [
    ("AnalyticCells.lean", "098e5b58b0ab3707f14747d7d41ca2f516dafdf8dcde2f2832b52ffafc6f2235"),
    ("GridDisplaysSuffix.lean", "c41bc9b65dc1dbe8dc3e8754d0da487525bdd826f6519c33333aef66823ff739"),
]
parts = []
for filename, expected in sources:
    data = (root / filename).read_bytes()
    if sha256(data).hexdigest() != expected:
        raise ValueError(filename)
    parts.append(data)
combined = b"".join(parts)
reports = [x.decode() for x in re.findall(rb"^#print axioms ([\w.]+)$", combined, re.MULTILINE)]
if len(reports) != 42 or len(set(reports)) != 42:
    raise ValueError("Expected 42 independent axiom reports")
manifest = {"artifact": "AnalyticSigned.lean", "sha256": sha256(combined).hexdigest(),
            "sources": [{"filename": k, "sha256": v} for k, v in sources],
            "expected_axiom_reports": reports,
            "assembler_sha256": sha256(Path(__file__).read_bytes()).hexdigest()}
(root / manifest["artifact"]).write_bytes(combined)
(root / "ANALYTIC_SIGNED_INPUT.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(manifest["sha256"])
