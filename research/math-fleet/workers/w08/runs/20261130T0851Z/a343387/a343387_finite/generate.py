#!/usr/bin/env python3
"""Generate the explicit finite A343387 certificate; this does not run Lean."""
from pathlib import Path
from math import isqrt
import hashlib
import json

OUT = Path(__file__).resolve().parent
TARGET = "oeis-a343387.R1.H1"
LIMIT = 300


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def generate():
    # Every summand is nonnegative. Any representation of n <= 300 has:
    # x^2 <= 300, y^2 <= 601, z^4 <= 2407.
    max_x = isqrt(LIMIT)
    max_y = isqrt(2 * LIMIT + 1)
    max_z = 0
    while (max_z + 1) ** 4 <= 8 * LIMIT + 7:
        max_z += 1
    witnesses = {}
    for x in range(max_x + 1):
        for y in range(1, max_y + 1):
            for z in range(1, max_z + 1):
                n = x * x + (y * y) // 2 + (z ** 4) // 8
                if n <= LIMIT:
                    witnesses.setdefault(n, (x, y, z))
    assert set(witnesses) == set(range(LIMIT + 1))
    rows = []
    for n in range(LIMIT + 1):
        x, y, z = witnesses[n]
        assert y > 0 and z > 0
        assert x ** 2 + y ** 2 // 2 + z ** 4 // 8 == n
        rows.append({"n": n, "x": x, "y": y, "z": z})
    witness_doc = {
        "schema_version": 1,
        "target": TARGET,
        "range": {"minimum": 0, "maximum": LIMIT, "inclusive": True},
        "division": "Natural-number floor division, denominators 2 and 8.",
        "selection": "Lexicographically first (x,y,z) in the complete finite search box.",
        "search_bounds": {"x": [0, max_x], "y": [1, max_y], "z": [1, max_z]},
        "witness_count": len(rows),
        "witnesses": rows,
    }
    witness_raw = (json.dumps(witness_doc, indent=2) + "\n").encode()
    proof = (
        "import OMAReductions.R_oeis_a343387_R1\n\n"
        "/-! Explicit positive-y, positive-z witnesses for A343387's finite step,\n"
        "including both endpoints 0 and 300. Every closed arithmetic claim is\n"
        "checked by ordinary proof-producing normalization. -/\n\n"
        "theorem OMA.solution : OMA.R_oeis_a343387_R1.H1 := by\n"
        "  intro n hmax\n"
        "  interval_cases n\n"
    )
    for row in rows:
        n, x, y, z = (row[k] for k in ("n", "x", "y", "z"))
        proof += f"  · exact ⟨{x}, {y}, {z}, by norm_num⟩ -- n = {n}\n"
    proof_raw = proof.encode()
    guard = (
        "example : ∀ n : ℕ, n ≤ 300 → ∃ x y z : ℕ,\n"
        "    0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n :=\n"
        "  _root_.OMA.solution\n"
    )
    (OUT / "witnesses.json").write_bytes(witness_raw)
    (OUT / "proof.lean").write_bytes(proof_raw)
    (OUT / "literal_guard.lean.txt").write_text(guard)
    certificate = {
        "target": TARGET,
        "candidate_path": "proofs/" + TARGET + ".lean",
        "status": "candidate_not_yet_kernel_checked",
        "proof_bytes": len(proof_raw),
        "proof_sha256": sha256(proof_raw),
        "witnesses_sha256": sha256(witness_raw),
        "witness_count": len(rows),
        "all_integer_arithmetic_checks_passed": True,
        "local_lean_run": False,
        "first_witness": rows[0],
        "last_witness": rows[-1],
        "largest_selected_coordinates": {
            k: max(row[k] for row in rows) for k in ("x", "y", "z")
        },
    }
    (OUT / "GENERATION.json").write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps(certificate, indent=2))


if __name__ == "__main__":
    generate()

