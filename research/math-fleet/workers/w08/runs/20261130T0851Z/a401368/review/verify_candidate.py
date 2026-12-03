#!/usr/bin/env python3
"""Independent exact source, expanded predicate guard and sieve audit."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import re

from independent_enumeration import compute, nat_sub, predicates, sieve, valid

ROOT = Path(__file__).resolve().parents[1]
CANDIDATE = ROOT / "a401368_finite"
EXPECTED = {
    "proof.lean": "c09a4265ff4ed9dc39c45f1d6574b30f527818a9354386fbe85b26e86a9fba49",
    "witnesses.json": "1df730736f818539c1de850dcaef40f746f0656c13143b01e83195caec38cdfa",
    "literal_guard.lean.txt": "68ae1ec0dccd62d34b81edbe0b770e24a85910839ba5c55b2656f5a1cdd0ccc1",
}
PREFIX = """import OMAReductions.R_oeis_a401368_R1

/-! Explicit witnesses for the existing finite range 3 <= n <= 300.
Reduction and recorded finite assertion: @dogaozden.
Conjecture attribution in the statement: Ali Ashter.
The two prime predicates retain both neighbor directions in the naturals. -/

theorem OMA.solution : OMA.R_oeis_a401368_R1.H1 := by
  intro n hmax hpos
  have hmin : 3 ≤ n := by omega
  simp only [OMA.S_oeis_a401368.IsTwinPrime, OMA.S_oeis_a401368.IsCousinPrime]
  interval_cases n
"""


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def unique(pairs):
    out = {}
    for k, v in pairs:
        assert k not in out
        out[k] = v
    return out


def main():
    files = {name: (CANDIDATE / name).read_bytes() for name in EXPECTED}
    assert all(sha(files[name]) == digest for name, digest in EXPECTED.items())
    data = json.loads(files["witnesses.json"], object_pairs_hook=unique)
    assert data["target"] == "oeis-a401368.R1.H1"
    assert data["range"] == {"minimum": 3, "maximum": 300, "inclusive": True}
    rows = data["witnesses"]
    assert len(rows) == 298 and data["vacuous_inputs"] == [0, 1, 2]
    prime = sieve()
    twin, cousin = predicates(prime)
    reconstructed = PREFIX
    directions = Counter()
    p_gt_q, truncated_q, roles_not_swappable = [], [], []
    for n, row in enumerate(rows, 3):
        assert set(row) == {"n", "p", "q", "twin_direction", "twin_neighbor", "cousin_direction", "cousin_neighbor"}
        assert type(row["n"]) is int and row["n"] == n
        p, q = row["p"], row["q"]
        assert valid(n, p, q, prime)
        for name, number, distance in (("twin", p, 2), ("cousin", q, 4)):
            direction, neighbor = row[name + "_direction"], row[name + "_neighbor"]
            assert direction in {"minus", "plus"} and type(neighbor) is int
            assert neighbor == (nat_sub(number, distance) if direction == "minus" else number + distance)
            assert prime[neighbor]
        directions[(row["twin_direction"], row["cousin_direction"])] += 1
        if p > q:
            p_gt_q.append(n)
        if q < 4:
            truncated_q.append(n)
        if not (twin[q] and cousin[p]):
            roles_not_swappable.append(n)
        reconstructed += f"  · exact ⟨{p}, {q}, by norm_num⟩ -- n = {n}\n"
    assert reconstructed.encode() == files["proof.lean"]

    source = (ROOT / "a401368_admission/STATEMENT.lean").read_text()
    reduction = (ROOT / "a401368_admission/REDUCTION.lean").read_text()
    twin_def = re.search(r"^def IsTwinPrime \(p : ℕ\) : Prop := (.+)$", source, flags=re.M)
    cousin_def = re.search(r"^def IsCousinPrime \(q : ℕ\) : Prop := (.+)$", source, flags=re.M)
    h1 = re.search(r"def H1 : Prop :=\s*(.*?)\n\n/-- The open part", reduction, flags=re.S)
    guard = re.fullmatch(r"example : (.+) :=\s+_root_\.OMA\.solution\n", files["literal_guard.lean.txt"].decode(), flags=re.S)
    assert twin_def and cousin_def and h1 and guard
    compact = lambda s: re.sub(r"\s+", "", s)
    h1_text = compact(h1[1])
    prefix = "∀n:ℕ,n≤300→("
    assert h1_text.startswith(prefix) and h1_text.endswith(")")
    expanded = prefix[:-1] + h1_text[len(prefix):-1]
    assert expanded.count("IsTwinPrimep") == expanded.count("IsCousinPrimeq") == 1
    expanded = expanded.replace("IsTwinPrimep", "(" + compact(twin_def[1]) + ")")
    expanded = expanded.replace("IsCousinPrimeq", "(" + compact(cousin_def[1]) + ")")
    assert expanded == compact(guard[1])

    independent = compute()
    different = []
    for row, other in zip(rows, independent["rows"]):
        assert row["n"] == other[0] and other[1] > 0
        if (row["p"], row["q"]) != tuple(other[2:]):
            different.append(row["n"])
    result = {
        "schema_version": 1,
        "status": "PASS_EXACT_SOURCE_EXPANDED_GUARD_AND_SIEVE_CHECK",
        "target_id": "oeis-a401368.R1.H1",
        "proof_bytes": len(files["proof.lean"]),
        "proof_sha256": sha(files["proof.lean"]),
        "proof_git_blob": blob(files["proof.lean"]),
        "witnesses_sha256": sha(files["witnesses.json"]),
        "literal_guard_sha256": sha(files["literal_guard.lean.txt"]),
        "required_n_inclusive": [3, 300],
        "vacuous_n": [0, 1, 2],
        "checked_witnesses": len(rows),
        "all_exact_predicates_and_sum_identities_pass": True,
        "all_selected_neighbor_certificates_pass": True,
        "direction_counts": {a + "/" + b: count for (a, b), count in sorted(directions.items())},
        "p_greater_than_q_inputs": p_gt_q,
        "cousin_q_below_four_inputs": truncated_q,
        "non_swappable_role_inputs": roles_not_swappable,
        "complete_source_reconstruction_equal": True,
        "literal_guard_equals_expanded_H1": True,
        "guard_normalization": "Literal predicate expansion, whitespace, and redundant outer right-associative implication parentheses only",
        "independent_method": independent["method"],
        "independent_witness_difference_count": len(different),
        "independent_witness_differing_n": different,
        "first_candidate_witness": rows[0],
        "last_candidate_witness": rows[-1],
        "resource_options": {},
        "imported_parent_or_reduction_main_used": False,
        "prior_reduction_and_finite_assertion_credit": "@dogaozden",
        "parent_conjecture_credit": "Ali Ashter, as recorded in the source",
        "lint_execution_performed_by_this_script": False,
        "lean_run_performed": False,
        "novelty_claim": False,
        "parent_conjecture_closed": False,
    }
    destination = Path(__file__).with_name("CANDIDATE_CHECK.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k not in {"independent_witness_differing_n", "non_swappable_role_inputs"}}, indent=2))


if __name__ == "__main__":
    main()
