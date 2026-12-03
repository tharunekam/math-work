#!/usr/bin/env python3
"""Generate an explicit finite A343411 certificate using integer arithmetic.

This standalone script uses only the Python standard library. Its outputs are
witness data and an ordinary Lean proof candidate; it does not invoke Lean.
"""

from pathlib import Path
import hashlib
import json


OUT = Path(__file__).resolve().parent
TARGET = "oeis-a343411.R1.H1"
LIMIT = 200


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def json_bytes(value):
    return (json.dumps(value, indent=2) + "\n").encode()


def generate():
    max_x = 1
    while (max_x + 1) ** 3 <= LIMIT:
        max_x += 1
    max_y = 1
    while (max_y + 1) ** 3 // 2 <= LIMIT:
        max_y += 1
    max_z = 1
    while (max_z + 1) ** 3 // 3 <= LIMIT:
        max_z += 1
    max_w = 0
    while 2 ** (max_w + 1) <= LIMIT:
        max_w += 1

    found = {}
    trials = 0
    for x in range(1, max_x + 1):
        for y in range(1, max_y + 1):
            for z in range(1, max_z + 1):
                for w in range(max_w + 1):
                    trials += 1
                    n = x ** 3 + y ** 3 // 2 + z ** 3 // 3 + 2 ** w
                    if 2 <= n <= LIMIT:
                        found.setdefault(n, (x, y, z, w))
    assert set(found) == set(range(2, LIMIT + 1))
    rows = []
    for n in range(2, LIMIT + 1):
        x, y, z, w = found[n]
        assert min(x, y, z) > 0 and w >= 0
        assert x ** 3 + y ** 3 // 2 + z ** 3 // 3 + 2 ** w == n
        rows.append({"n": n, "x": x, "y": y, "z": z, "w": w})

    witness_doc = {
        "schema_version": 1,
        "target": TARGET,
        "range": {"minimum": 2, "maximum": LIMIT, "inclusive": True},
        "zero_and_one_cases": "The original implication has premise 1 < n, so n = 0 and n = 1 are vacuous.",
        "division": "Natural-number division, evaluated as Python // on nonnegative integers.",
        "selection": "Lexicographically first (x,y,z,w) in the complete finite search box.",
        "search_bounds": {"x": [1, max_x], "y": [1, max_y], "z": [1, max_z], "w": [0, max_w]},
        "trial_count": trials,
        "witness_count": len(rows),
        "witnesses": rows,
    }
    witness_raw = json_bytes(witness_doc)
    proof = (
        "import OMAReductions.R_oeis_a343411_R1\n\n"
        "/-! Explicit witnesses for every n with 1 < n and n at most 200.\n"
        "The first three coordinates are positive; division is in the naturals.\n"
        "Ordinary arithmetic normalization verifies each closed identity. -/\n\n"
        "theorem OMA.solution : OMA.R_oeis_a343411_R1.H1 := by\n"
        "  intro n hmax hpos\n"
        "  have hmin : 2 ≤ n := by omega\n"
        "  interval_cases n\n"
    )
    for row in rows:
        n, x, y, z, w = (row[k] for k in ("n", "x", "y", "z", "w"))
        proof += f"  · exact ⟨{x}, {y}, {z}, {w}, by norm_num⟩ -- n = {n}\n"
    proof_raw = proof.encode()
    guard = (
        "example : ∀ n : ℕ, n ≤ 200 → 1 < n →\n"
        "    ∃ x y z w : ℕ,\n"
        "      0 < x ∧ 0 < y ∧ 0 < z ∧\n"
        "        x ^ 3 + y ^ 3 / 2 + z ^ 3 / 3 + 2 ^ w = n :=\n"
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
        "local_lean_run": False,
        "first_witness": rows[0],
        "last_witness": rows[-1],
        "largest_selected_coordinates": {k: max(row[k] for row in rows) for k in ("x", "y", "z", "w")},
    }
    (OUT / "GENERATION.json").write_bytes(json_bytes(result))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    generate()
