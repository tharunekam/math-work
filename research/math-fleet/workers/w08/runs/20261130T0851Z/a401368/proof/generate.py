#!/usr/bin/env python3
"""Generate A401368 H1 by trial division and direct per-n witness search.

Standard-library only; no Lean invocation. Existing reduction and finite
assertion: @dogaozden. Conjecture attribution in the statement: Ali Ashter.
"""
from pathlib import Path
from math import isqrt
import hashlib
import json

OUT = Path(__file__).resolve().parent
TARGET = "oeis-a401368.R1.H1"
LIMIT = 300


def prime(value):
    return value >= 2 and all(value % d != 0 for d in range(2, isqrt(value) + 1))


def companion(value, distance):
    if not prime(value):
        return None
    lower = max(0, value - distance)
    if prime(lower):
        return ("minus", lower)
    upper = value + distance
    if prime(upper):
        return ("plus", upper)
    return None


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def dump(name, value):
    raw = (json.dumps(value, indent=2) + "\n").encode()
    (OUT / name).write_bytes(raw)
    return raw


def generate():
    rows = []
    trials = 0
    for n in range(3, LIMIT + 1):
        for p in range(2 * n + 1):
            trials += 1
            q = 2 * n - p
            twin = companion(p, 2)
            cousin = companion(q, 4)
            if twin is not None and cousin is not None:
                row = {
                    "n": n, "p": p, "q": q,
                    "twin_direction": twin[0], "twin_neighbor": twin[1],
                    "cousin_direction": cousin[0], "cousin_neighbor": cousin[1],
                }
                assert prime(p) and prime(q)
                assert prime(max(0, p - 2)) or prime(p + 2)
                assert prime(max(0, q - 4)) or prime(q + 4)
                assert p + q == 2 * n
                rows.append(row)
                break
        else:
            raise ValueError(f"no witness for n={n}")
    assert [row["n"] for row in rows] == list(range(3, LIMIT + 1))
    witness_doc = {
        "schema_version": 1,
        "target": TARGET,
        "range": {"minimum": 3, "maximum": LIMIT, "inclusive": True},
        "vacuous_inputs": [0, 1, 2],
        "equality_orientation": "p + q = 2 * n",
        "twin_predicate": "prime(p) and (prime(max(0,p-2)) or prime(p+2))",
        "cousin_predicate": "prime(q) and (prime(max(0,q-4)) or prime(q+4))",
        "no_pair_ordering_required": True,
        "primality_method": "Trial division by every integer from 2 through isqrt(value).",
        "search_method": "For each n, select the first ascending p in 0..2*n for which q=2*n-p satisfies the exact two predicates.",
        "companion_selection": "Prefer the lower prime neighbor, otherwise choose the upper prime neighbor; natural subtraction is truncated.",
        "complete_search_bounds": {"p": [0, 600], "q": [0, 600], "neighbor_maximum": 604},
        "tried_pairs_before_first_success_sum": trials,
        "witness_count": len(rows),
        "prior_work_credit": {"reduction_and_recorded_finite_assertion": "@dogaozden", "conjecture_attribution_in_statement": "Ali Ashter"},
        "witnesses": rows,
    }
    witness_raw = dump("witnesses.json", witness_doc)
    proof = (
        "import OMAReductions.R_oeis_a401368_R1\n\n"
        "/-! Explicit witnesses for the existing finite range 3 <= n <= 300.\n"
        "Reduction and recorded finite assertion: @dogaozden.\n"
        "Conjecture attribution in the statement: Ali Ashter.\n"
        "The two prime predicates retain both neighbor directions in the naturals. -/\n\n"
        "theorem OMA.solution : OMA.R_oeis_a401368_R1.H1 := by\n"
        "  intro n hmax hpos\n"
        "  have hmin : 3 ≤ n := by omega\n"
        "  simp only [OMA.S_oeis_a401368.IsTwinPrime, OMA.S_oeis_a401368.IsCousinPrime]\n"
        "  interval_cases n\n"
    )
    for row in rows:
        proof += f"  · exact ⟨{row['p']}, {row['q']}, by norm_num⟩ -- n = {row['n']}\n"
    proof_raw = proof.encode()
    (OUT / "proof.lean").write_bytes(proof_raw)
    guard = (
        "example : ∀ n : ℕ, n ≤ 300 → 2 < n →\n"
        "    ∃ p q : ℕ,\n"
        "      (Nat.Prime p ∧ (Nat.Prime (p - 2) ∨ Nat.Prime (p + 2))) ∧\n"
        "      (Nat.Prime q ∧ (Nat.Prime (q - 4) ∨ Nat.Prime (q + 4))) ∧\n"
        "      p + q = 2 * n :=\n"
        "  _root_.OMA.solution\n"
    ).encode()
    (OUT / "literal_guard.lean.txt").write_bytes(guard)
    result = {
        "target": TARGET,
        "candidate_path": "proofs/" + TARGET + ".lean",
        "status": "candidate_not_yet_kernel_checked",
        "proof_bytes": len(proof_raw), "proof_sha256": sha(proof_raw), "proof_git_blob": blob(proof_raw),
        "witnesses_sha256": sha(witness_raw), "witness_count": len(rows),
        "literal_guard_sha256": sha(guard),
        "all_exact_prime_and_sum_conditions_checked": True,
        "local_lean_run": False, "resource_options": {},
        "first_witness": rows[0], "last_witness": rows[-1],
        "largest_selected_values": {name: max(row[name] for row in rows) for name in ("p", "q", "twin_neighbor", "cousin_neighbor")},
        "selected_p_greater_than_q_count": sum(row["p"] > row["q"] for row in rows),
        "selected_cousin_q_below_four_count": sum(row["q"] < 4 for row in rows),
        "imported_parent_main_used": False,
        "mathematical_novelty_claim": False,
    }
    dump("GENERATION.json", result)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    generate()
