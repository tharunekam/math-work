#!/usr/bin/env python3
"""Exact source/guard/arithmetic audit; does not execute Lean or author code."""

import hashlib
import json
from pathlib import Path
import re

from independent_enumeration import compute, valid

ROOT = Path(__file__).resolve().parents[1]
CANDIDATE = ROOT / "a275656_finite"
EXPECTED = {
    "proof.lean": "848cdb678bf9e127d6b3fa5df1ddd28a5dd88aca65934efe1669603adaef1aa0",
    "witnesses.json": "80a56ae3728a3e6a405e198d70df5d781d31e51ce1b86704bb3854406b93f6d4",
    "literal_guard.lean.txt": "680ef62ca5bd8a919a0fd0ecefa09ec85cc7c93f82c107d8d0647ad7b1fe98d9",
}

PREFIX = """import OMAReductions.R_oeis_a275656_R1

/-! Explicit witnesses for the existing positive finite range n <= 200.
Credit for the reduction and recorded finite assertion: @dogaozden.
Both ordering constraints and the original expression are retained. -/

theorem OMA.solution : OMA.R_oeis_a275656_R1.H1 := by
  intro n hmax hpos
  have hmin : 1 ≤ n := by omega
  interval_cases n
"""


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def unique(pairs):
    out = {}
    for key, value in pairs:
        assert key not in out
        out[key] = value
    return out


def main():
    files = {name: (CANDIDATE / name).read_bytes() for name in EXPECTED}
    assert all(sha(files[name]) == digest for name, digest in EXPECTED.items())
    data = json.loads(files["witnesses.json"], object_pairs_hook=unique)
    assert data["target"] == "oeis-a275656.R1.H1"
    assert data["range"] == {"minimum": 1, "maximum": 200, "inclusive": True}
    rows = data["witnesses"]
    assert len(rows) == 200
    reconstructed = PREFIX
    witnesses = []
    for n, row in enumerate(rows, 1):
        assert set(row) == {"n", "k", "x", "y", "z"}
        assert type(row["n"]) is int and row["n"] == n
        witness = tuple(row[key] for key in ("k", "x", "y", "z"))
        assert valid(n, witness)
        witnesses.append(witness)
        reconstructed += "  · exact ⟨" + ", ".join(map(str, witness)) + f", by norm_num⟩ -- n = {n}\n"
    assert reconstructed.encode() == files["proof.lean"]

    source = (ROOT / "a275656_admission/REDUCTION.lean").read_text()
    h1 = re.search(r"def H1 : Prop :=\s*(.*?)\n\n/-- The open part", source, flags=re.S)
    guard = re.fullmatch(r"example : (.+) :=\s+_root_\.OMA\.solution\n", files["literal_guard.lean.txt"].decode(), flags=re.S)
    assert h1 and guard
    compact = lambda s: re.sub(r"\s+", "", s)
    h1_text, guard_text = compact(h1[1]), compact(guard[1])
    # Lean arrows associate to the right. Remove only the redundant pair around
    # the complete 0<n implication; retain the arithmetic parentheses exactly.
    implication_prefix = "∀n:ℕ,n≤200→("
    assert h1_text.startswith(implication_prefix) and h1_text.endswith(")")
    normalized_h1 = implication_prefix[:-1] + h1_text[len(implication_prefix):-1]
    assert normalized_h1 == guard_text

    separate = compute()
    different = []
    for n, (witness, independent_row) in enumerate(zip(witnesses, separate["rows"]), 1):
        assert independent_row[0] == n and independent_row[1] > 0
        other = tuple(independent_row[2:])
        assert valid(n, other)
        if other != witness:
            different.append(n)
    result = {
        "schema_version": 1,
        "status": "PASS_EXACT_SOURCE_AND_INTEGER_ARITHMETIC",
        "target_id": "oeis-a275656.R1.H1",
        "proof_bytes": len(files["proof.lean"]),
        "proof_sha256": sha(files["proof.lean"]),
        "proof_git_blob": blob(files["proof.lean"]),
        "witnesses_sha256": sha(files["witnesses.json"]),
        "literal_guard_sha256": sha(files["literal_guard.lean.txt"]),
        "checked_witnesses": 200,
        "required_n_inclusive": [1, 200],
        "zero_case_vacuous": True,
        "all_variables_natural_and_both_order_constraints_checked": True,
        "all_exact_identities_pass": True,
        "complete_source_reconstruction_equal": True,
        "guard_matches_exact_H1": True,
        "guard_normalization": "whitespace and only redundant outer parentheses around the right-associative 0<n implication",
        "independent_method": separate["method"],
        "independent_witness_difference_count": len(different),
        "independent_witness_differing_n": different,
        "first_witness": rows[0],
        "last_witness": rows[-1],
        "resource_options": {},
        "prior_finite_verification_and_reduction_credit": "@dogaozden",
        "lint_execution_performed_by_this_script": False,
        "lean_run_performed": False,
        "novelty_claim": False,
        "parent_conjecture_closed": False,
    }
    destination = Path(__file__).with_name("CANDIDATE_CHECK.json")
    destination.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "independent_witness_differing_n"}, indent=2))


if __name__ == "__main__":
    main()
