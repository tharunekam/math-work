"""Build the pinned analytic-cell module and record its exact input bytes."""
from pathlib import Path
from hashlib import sha256
import json
import re

root = Path(__file__).resolve().parent
components = [
    ("AnalyticCore.lean", "5f4e34027d096defe00840c044abb1e63078e64b047de099ef32c86217a9e1f1"),
    ("ReferenceBoundSuffix.lean", "0b3585b03682b4927c0a00fcaa64cfbe24e6ecb0c1f3798b75533dc06dc90ade"),
    ("CellBoundSuffix.lean", "0b100ca4d0ba3e1be02c431a905b66e51435ac7ee84ff915256b0ec5f722bb0f"),
    ("GridBandsSuffix.lean", "c7c86ae0fa408f7ec55ee738dafd7b5c99c713ee3ceda57ed41a4aebe7dda635"),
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
