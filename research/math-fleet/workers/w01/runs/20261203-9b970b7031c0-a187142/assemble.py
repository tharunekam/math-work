#!/usr/bin/env python3
"""Assemble the exact one-file submission from independently maintained components."""
from pathlib import Path

root = Path(__file__).resolve().parents[2]
runtime = root / "lean-runtime"
parts = [runtime / name for name in (
    "A187142Bridge.lean", "A187142Certificate.lean", "A187142Stream.lean",
    "A187142Minimum.lean")]
parts.extend([root / "work/a187142/certificates/Lookup.lean", runtime / "A187142Integration.lean"])
header = """import OMAReductions.R_oeis_a187142_R1

-- Exact finite-range obligation: A187142.R1.H1, 2 <= n <= 13.
-- Closed integer cycle certificates are checked by Lean's kernel.
-- This formalizes known listed values; the infinite tail H2 remains open.

"""
body = []
for path in parts:
    text = path.read_text()
    text = "\n".join(line for line in text.splitlines() if not line.startswith("import "))
    body.append("-- Component: " + path.name + "\n" + text.strip() + "\n")
out = runtime / "checker/proofs/oeis-a187142.R1.H1.lean"
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text(header + "\n".join(body))
print(out)
