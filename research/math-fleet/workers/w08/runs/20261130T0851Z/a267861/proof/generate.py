#!/usr/bin/env python3
"""Generate the exact finite A267861 H1 certificate without running Lean.

Existing reduction / recorded finite-verification credit: @prathameshnium.
Parent statement formalization credit: @Interne52105110.
This standalone script uses only the Python standard library.
"""

from pathlib import Path
import hashlib
import json


OUT = Path(__file__).resolve().parent
TARGET = "oeis-a267861.R1.H1"
LIMIT = 1000
RESOURCE_OPTIONS = {"maxHeartbeats": 4000000, "maxRecDepth": 4096}


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def json_bytes(value):
    return (json.dumps(value, indent=2) + "\n").encode()


def largest_fourth_root(weight):
    value = 0
    while weight * (value + 1) ** 4 <= LIMIT:
        value += 1
    return value


def value_of(t, u, v, w, x, y, z):
    return 2 * t + u ** 4 + v ** 4 + 2 * w ** 4 + 3 * x ** 4 + 4 * y ** 4 + 6 * z ** 4


def generate():
    max_v = largest_fourth_root(1)
    max_w = largest_fourth_root(2)
    max_x = largest_fourth_root(3)
    max_y = largest_fourth_root(4)
    max_z = largest_fourth_root(6)
    found = {}
    trials = 0
    for t in range(2):
        for u in range(max_v + 1):
            for v in range(max(1, u), max_v + 1):
                for w in range(max_w + 1):
                    for x in range(max_x + 1):
                        for y in range(max_y + 1):
                            for z in range(max_z + 1):
                                trials += 1
                                n = value_of(t, u, v, w, x, y, z)
                                if 1 <= n <= LIMIT:
                                    found.setdefault(n, (t, u, v, w, x, y, z))
    assert set(found) == set(range(1, LIMIT + 1))
    rows = []
    for n in range(1, LIMIT + 1):
        t, u, v, w, x, y, z = found[n]
        assert min(t, u, v, w, x, y, z) >= 0
        assert t <= 1 and u <= v and 0 < v
        assert n == value_of(t, u, v, w, x, y, z)
        rows.append({"n": n, "t": t, "u": u, "v": v, "w": w, "x": x, "y": y, "z": z})

    witness_doc = {
        "schema_version": 1,
        "target": TARGET,
        "range": {"minimum": 1, "maximum": LIMIT, "inclusive": True},
        "equality_orientation": "n = 2*t + u^4 + v^4 + 2*w^4 + 3*x^4 + 4*y^4 + 6*z^4",
        "side_conditions": ["t <= 1", "u <= v", "0 < v"],
        "selection": "Lexicographically first (t,u,v,w,x,y,z) in the complete finite search box satisfying u <= v and v > 0.",
        "search_bounds": {"t": [0, 1], "u": [0, max_v], "v": [1, max_v], "w": [0, max_w], "x": [0, max_x], "y": [0, max_y], "z": [0, max_z]},
        "trial_count": trials,
        "witness_count": len(rows),
        "prior_work_credit": {"reduction_and_recorded_finite_verification": "@prathameshnium", "parent_statement_formalization": "@Interne52105110"},
        "witnesses": rows,
    }
    witness_raw = json_bytes(witness_doc)
    proof = (
        "import OMAReductions.R_oeis_a267861_R1\n\n"
        "/-! Explicit witnesses for the existing registered finite range 1 <= n <= 1000.\n"
        "Reduction and recorded finite-verification credit: @prathameshnium.\n"
        "Parent statement formalization credit: @Interne52105110.\n"
        "Ordinary arithmetic normalization checks every witness and side condition. -/\n\n"
        "set_option maxHeartbeats 4000000 in\n"
        "set_option maxRecDepth 4096 in\n"
        "theorem OMA.solution : OMA.R_oeis_a267861_R1.H1 := by\n"
        "  intro n hmin hmax\n"
        "  interval_cases n\n"
    )
    for row in rows:
        n, t, u, v, w, x, y, z = (row[k] for k in ("n", "t", "u", "v", "w", "x", "y", "z"))
        proof += f"  · exact ⟨{t}, {u}, {v}, {w}, {x}, {y}, {z}, by norm_num⟩ -- n = {n}\n"
    proof_raw = proof.encode()
    guard = (
        "example : ∀ n : ℕ, 1 ≤ n → n ≤ 1000 →\n"
        "    ∃ t u v w x y z : ℕ,\n"
        "      t ≤ 1 ∧ u ≤ v ∧ 0 < v ∧\n"
        "        n = 2 * t + u ^ 4 + v ^ 4 + 2 * w ^ 4 +\n"
        "          3 * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4 :=\n"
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
        "all_side_conditions_checked": True,
        "local_lean_run": False,
        "resource_options": RESOURCE_OPTIONS,
        "resource_options_scope": "Each numeric resource option is scoped to the theorem with in; neither setting is unlimited.",
        "first_witness": rows[0],
        "last_witness": rows[-1],
        "largest_selected_coordinates": {k: max(row[k] for row in rows) for k in ("t", "u", "v", "w", "x", "y", "z")},
    }
    (OUT / "GENERATION.json").write_bytes(json_bytes(result))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    generate()
