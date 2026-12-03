#!/usr/bin/env python3
"""Generate the exact A275656 finite certificate without invoking Lean.

Credit for the existing reduction and recorded finite assertion: @dogaozden.
This standalone generator uses only the Python standard library.
"""
from pathlib import Path
from math import isqrt
import hashlib
import json

OUT = Path(__file__).resolve().parent
TARGET = "oeis-a275656.R1.H1"
LIMIT = 200


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def json_bytes(value):
    return (json.dumps(value, indent=2) + "\n").encode()


def generate():
    max_k = 0
    while 4 ** (max_k + 1) <= LIMIT:
        max_k += 1
    max_z = isqrt(LIMIT)
    found = {}
    trials = 0
    for k in range(max_k + 1):
        for x in range(max_z + 1):
            for y in range(x, max_z + 1):
                for z in range(y, max_z + 1):
                    trials += 1
                    n = 4 ** k * (1 + x ** 2 + y ** 2) + z ** 2
                    if 1 <= n <= LIMIT:
                        found.setdefault(n, (k, x, y, z))
    assert set(found) == set(range(1, LIMIT + 1))
    rows = []
    for n in range(1, LIMIT + 1):
        k, x, y, z = found[n]
        assert min(k, x, y, z) >= 0
        assert x <= y and y <= z
        assert 4 ** k * (1 + x ** 2 + y ** 2) + z ** 2 == n
        rows.append({"n": n, "k": k, "x": x, "y": y, "z": z})

    witness_doc = {
        "schema_version": 1,
        "target": TARGET,
        "range": {"minimum": 1, "maximum": LIMIT, "inclusive": True},
        "zero_case": "The original implication requires 0 < n, so n = 0 is vacuous.",
        "equality_orientation": "4^k * (1 + x^2 + y^2) + z^2 = n",
        "side_conditions": ["x <= y", "y <= z"],
        "selection": "Lexicographically first (k,x,y,z) in the complete finite search box with x <= y <= z.",
        "search_bounds": {"k": [0, max_k], "x": [0, max_z], "y": [0, max_z], "z": [0, max_z]},
        "trial_count": trials,
        "witness_count": len(rows),
        "prior_work_credit": "@dogaozden: existing reduction and recorded finite assertion",
        "witnesses": rows,
    }
    witness_raw = json_bytes(witness_doc)
    proof = (
        "import OMAReductions.R_oeis_a275656_R1\n\n"
        "/-! Explicit witnesses for the existing positive finite range n <= 200.\n"
        "Credit for the reduction and recorded finite assertion: @dogaozden.\n"
        "Both ordering constraints and the original expression are retained. -/\n\n"
        "theorem OMA.solution : OMA.R_oeis_a275656_R1.H1 := by\n"
        "  intro n hmax hpos\n"
        "  have hmin : 1 ≤ n := by omega\n"
        "  interval_cases n\n"
    )
    for row in rows:
        n, k, x, y, z = (row[name] for name in ("n", "k", "x", "y", "z"))
        proof += f"  · exact ⟨{k}, {x}, {y}, {z}, by norm_num⟩ -- n = {n}\n"
    proof_raw = proof.encode()
    guard = (
        "example : ∀ n : ℕ, n ≤ 200 → 0 < n →\n"
        "    ∃ k x y z : ℕ,\n"
        "      x ≤ y ∧ y ≤ z ∧\n"
        "        4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n :=\n"
        "  _root_.OMA.solution\n"
    )
    (OUT / "witnesses.json").write_bytes(witness_raw)
    (OUT / "proof.lean").write_bytes(proof_raw)
    (OUT / "literal_guard.lean.txt").write_text(guard)
    result = {
        "target": TARGET,
        "candidate_path": "proofs/" + TARGET + ".lean",
        "status": "candidate_not_yet_kernel_checked",
        "proof_bytes": len(proof_raw),
        "proof_sha256": sha256(proof_raw),
        "proof_git_blob": git_blob(proof_raw),
        "witnesses_sha256": sha256(witness_raw),
        "witness_count": len(rows),
        "all_integer_arithmetic_checks_passed": True,
        "all_order_constraints_checked": True,
        "local_lean_run": False,
        "resource_options": {},
        "first_witness": rows[0],
        "last_witness": rows[-1],
        "largest_selected_coordinates": {name: max(row[name] for row in rows) for name in ("k", "x", "y", "z")},
    }
    (OUT / "GENERATION.json").write_bytes(json_bytes(result))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    generate()
