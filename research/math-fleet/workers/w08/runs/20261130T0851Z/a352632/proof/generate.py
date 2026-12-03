#!/usr/bin/env python3
"""Generate a finite A352632 witness certificate and exact Lean candidate."""
from pathlib import Path
from math import isqrt
import hashlib
import json
import shutil

OUT = Path(__file__).resolve().parent
TARGET = "oeis-a352632.R1.H1"
LIMIT = 200


def sha256(raw):
    return hashlib.sha256(raw).hexdigest()


def generate():
    max_a = isqrt(LIMIT)
    max_b = 0
    while (1 + max_b + 1) * (1 + 2 * (max_b + 1)) <= LIMIT:
        max_b += 1
    max_c = 0
    while (max_c + 1) ** 4 <= LIMIT:
        max_c += 1
    max_d = 0
    while 2 * (max_d + 1) ** 4 <= LIMIT:
        max_d += 1
    found = {}
    trials = 0
    for a in range(1, max_a + 1):
        for b in range(max_b + 1):
            for c in range(max_c + 1):
                for d in range(max_d + 1):
                    trials += 1
                    n = (a + b) * (a + 2 * b) + c ** 4 + 2 * d ** 4
                    if 1 <= n <= LIMIT:
                        found.setdefault(n, (a, b, c, d))
    assert set(found) == set(range(1, LIMIT + 1))
    rows = []
    for n in range(1, LIMIT + 1):
        a, b, c, d = found[n]
        assert a > 0 and min(b, c, d) >= 0
        assert (a + b) * (a + 2 * b) + c ** 4 + 2 * d ** 4 == n
        rows.append({"n": n, "a": a, "b": b, "c": c, "d": d})
    witness_doc = {
        "schema_version": 1,
        "target": TARGET,
        "range": {"minimum": 1, "maximum": LIMIT, "inclusive": True},
        "zero_case": "The original implication has premise 0 < n, so n = 0 is vacuous.",
        "selection": "Lexicographically first (a,b,c,d) in the complete finite search box.",
        "search_bounds": {"a": [1, max_a], "b": [0, max_b], "c": [0, max_c], "d": [0, max_d]},
        "trial_count": trials,
        "witness_count": len(rows),
        "witnesses": rows,
    }
    witness_raw = (json.dumps(witness_doc, indent=2) + "\n").encode()
    proof = (
        "import OMAReductions.R_oeis_a352632_R1\n\n"
        "/-! Explicit witnesses for every positive n at most 200.\n"
        "Each tuple has positive a and natural b,c,d; ordinary arithmetic\n"
        "normalization proves the required polynomial identity. -/\n\n"
        "theorem OMA.solution : OMA.R_oeis_a352632_R1.H1 := by\n"
        "  intro n hmax hpos\n"
        "  have hmin : 1 ≤ n := by omega\n"
        "  interval_cases n\n"
    )
    for row in rows:
        n, a, b, c, d = (row[k] for k in ("n", "a", "b", "c", "d"))
        proof += f"  · exact ⟨{a}, {b}, {c}, {d}, by norm_num⟩ -- n = {n}\n"
    proof_raw = proof.encode()
    guard = (
        "example : ∀ n : ℕ, n ≤ 200 → 0 < n →\n"
        "    ∃ a b c d : ℕ,\n"
        "      0 < a ∧ (a + b) * (a + 2 * b) + c ^ 4 + 2 * d ^ 4 = n :=\n"
        "  _root_.OMA.solution\n"
    )
    (OUT / "witnesses.json").write_bytes(witness_raw)
    (OUT / "proof.lean").write_bytes(proof_raw)
    (OUT / "literal_guard.lean.txt").write_text(guard)
    for src, dst in [("REDUCTION.lean", "pinned_reduction.lean"), ("STATEMENT.lean", "pinned_statement.lean")]:
        shutil.copyfile(OUT.parent / "a352632_admission" / src, OUT / dst)
    result = {
        "target": TARGET,
        "candidate_path": "proofs/" + TARGET + ".lean",
        "status": "candidate_not_yet_kernel_checked",
        "proof_bytes": len(proof_raw),
        "proof_sha256": sha256(proof_raw),
        "proof_git_blob": hashlib.sha1(b"blob " + str(len(proof_raw)).encode() + b"\0" + proof_raw).hexdigest(),
        "witnesses_sha256": sha256(witness_raw),
        "witness_count": len(rows),
        "all_integer_arithmetic_checks_passed": True,
        "local_lean_run": False,
        "first_witness": rows[0],
        "last_witness": rows[-1],
        "largest_selected_coordinates": {k: max(row[k] for row in rows) for k in ("a", "b", "c", "d")},
    }
    (OUT / "GENERATION.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    generate()

