"""Assemble the warning-clean, stock-verifiable A093811 research theorem from its exact sources."""
import argparse
import hashlib
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("parent", type=Path)
parser.add_argument("components", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()

raw = args.parent.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "adbf2c2493541e210de2984f0b17cabbcb0bb6f2344def677df8a73b7cb4ba26"
lines = raw.decode().splitlines(keepends=True)
end = next(i for i, line in enumerate(lines) if line.startswith("theorem OMA.solution"))
body = "".join(lines[1:end])
unused = "      change w (low*10^places+(i*10^places+j))=_\n"
assert body.count(unused) == 1
# The preceding stock run's linter identified this single definitional no-op.
body = body.replace(unused, "")
parts = ["import Mathlib\nimport SharpHeads\n", body]
for name in ("UniformBound.lean", "ResidualByCard.lean", "SharpAnalytic.lean", "SharpFinal.lean"):
    parts.append((args.components / name).read_text())
cutoff = (args.components / "DecimalCutoff.lean").read_text()
parts.extend([cutoff[cutoff.index("namespace A093811.DecimalCutoff"):],
              (args.components / "UniformCutoff.lean").read_text(),
              (args.components / "SharpCutoff.lean").read_text()])
assembled = "\n".join(parts)
assert assembled.count("theorem sharp_earlier ") == 1
assert assembled.count("theorem uniform_earlier ") == 1
args.output.write_text(assembled)
