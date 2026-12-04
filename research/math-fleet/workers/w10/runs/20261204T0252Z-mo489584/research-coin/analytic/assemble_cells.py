"""Build the pinned analytic-cell module and record its exact input bytes."""
from pathlib import Path
from hashlib import sha256
import json
import re

root = Path(__file__).resolve().parent
components = [
    ("AnalyticCore.lean", "5f4e34027d096defe00840c044abb1e63078e64b047de099ef32c86217a9e1f1"),
    ("ReferenceBoundSuffix.lean", "77c557320132232f8dc11b9125945329483397e88e50adb9ceb7886da7fc24a3"),
    ("CellBoundSuffix.lean", "dc07ca82c511e01cc44c89b3fbc65416d2cf3c865756e8d71e989b132131370e"),
    ("GridBandsSuffix.lean", "cca0f12cce8a1d80f2e800657af4f8a59f9dee75aa91f553ec49da9faef36866"),
]
data = bytearray()
sources = []
for filename, expected in components:
    part = (root / filename).read_bytes()
    if sha256(part).hexdigest() != expected or not part.endswith(b"\n"):
        raise ValueError(filename)
    first = data.count(b"\n") + 1
    data.extend(part)
    sources.append({"filename": filename, "sha256": expected, "first_line": first,
                    "last_line": data.count(b"\n")})
reports = [s.decode() for s in re.findall(rb"^#print axioms ([\w.]+)$", data, re.MULTILINE)]
if len(reports) != len(set(reports)):
    raise ValueError("duplicate axiom report")
manifest = {"artifact": "AnalyticCells.lean", "sha256": sha256(data).hexdigest(),
            "sources": sources, "expected_axiom_reports": reports,
            "assembler_sha256": sha256(Path(__file__).read_bytes()).hexdigest()}
(root / manifest["artifact"]).write_bytes(data)
(root / "ANALYTIC_CELLS_INPUT.json").write_text(json.dumps(manifest, indent=2) + "\n")
print(manifest["sha256"], len(reports))
