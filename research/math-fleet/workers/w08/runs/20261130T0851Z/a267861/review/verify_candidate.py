#!/usr/bin/env python3
"""Check the frozen A267861 finite candidate without executing Lean or its generator."""

import hashlib
import json
from pathlib import Path
import re

from independent_enumeration import compute, valid

ROOT = Path(__file__).resolve().parents[1]
CANDIDATE = ROOT / "a267861_finite"
EXPECTED_PROOF_SHA = "ec766b9c6608b2346b7934db1af64f298faf56053679c0a325261043244e5cdd"
EXPECTED_WITNESSES_SHA = "97658e84cc0490355cf6aecd508b2085c3813a55e44b39954eab7176d6f5b60a"
EXPECTED_GUARD_SHA = "1c77a66829159c98c3bff8a9d181ca64fa958677ea217249ba0a1ab1db0fba7f"

PREFIX = """import OMAReductions.R_oeis_a267861_R1

/-! Explicit witnesses for the existing registered finite range 1 <= n <= 1000.
Reduction and recorded finite-verification credit: @prathameshnium.
Parent statement formalization credit: @Interne52105110.
Ordinary arithmetic normalization checks every witness and side condition. -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a267861_R1.H1 := by
  intro n hmin hmax
  interval_cases n
"""


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def unique(pairs):
    result = {}
    for k, v in pairs:
        assert k not in result, "duplicate JSON key"
        result[k] = v
    return result


def main():
    proof = (CANDIDATE / "proof.lean").read_bytes()
    witnesses_raw = (CANDIDATE / "witnesses.json").read_bytes()
    guard = (CANDIDATE / "literal_guard.lean.txt").read_bytes()
    assert sha(proof) == EXPECTED_PROOF_SHA
    assert sha(witnesses_raw) == EXPECTED_WITNESSES_SHA
    assert sha(guard) == EXPECTED_GUARD_SHA
    witnesses = json.loads(witnesses_raw, object_pairs_hook=unique)
    assert witnesses["target"] == "oeis-a267861.R1.H1"
    assert witnesses["range"] == {"minimum": 1, "maximum": 1000, "inclusive": True}
    rows = witnesses["witnesses"]
    assert len(rows) == 1000
    names = ("t", "u", "v", "w", "x", "y", "z")
    reconstructed = PREFIX
    source_witnesses = []
    for n, row in enumerate(rows, 1):
        assert set(row) == {"n", *names} and type(row["n"]) is int and row["n"] == n
        witness = tuple(row[k] for k in names)
        assert valid(n, witness)
        source_witnesses.append(witness)
        reconstructed += "  · exact ⟨" + ", ".join(map(str, witness)) + f", by norm_num⟩ -- n = {n}\n"
    assert reconstructed.encode() == proof, "candidate contains extra, missing or altered code"

    # Independently expand H1 from the authenticated reduction and compare every
    # token, ignoring formatting whitespace only, to the literal guard's type.
    reduction = (ROOT / "a267861_reconciliation" / "REDUCTION.lean").read_text()
    h1 = re.search(r"^def H1 : Prop := (.+)$", reduction, flags=re.M)
    assert h1
    guard_match = re.fullmatch(r"example : (.+) :=\s+_root_\.OMA\.solution\n", guard.decode(), flags=re.S)
    assert guard_match
    compact = lambda s: re.sub(r"\s+", "", s)
    assert compact(h1[1]) == compact(guard_match[1]), "literal guard differs from exact H1"

    independent = compute()
    independent_rows = independent["rows"]
    assert len(independent_rows) == len(rows)
    differing = []
    for n, (candidate_witness, separate_row) in enumerate(zip(source_witnesses, independent_rows), 1):
        assert separate_row[0] == n and separate_row[1] > 0
        other = tuple(separate_row[2:])
        assert valid(n, other)
        if candidate_witness != other:
            differing.append(n)

    result = {
        "schema_version": 1,
        "status": "PASS_EXACT_SOURCE_AND_INTEGER_ARITHMETIC",
        "target_id": "oeis-a267861.R1.H1",
        "proof_sha256": sha(proof),
        "proof_git_blob": blob(proof),
        "proof_bytes": len(proof),
        "witnesses_sha256": sha(witnesses_raw),
        "literal_guard_sha256": sha(guard),
        "n_range_inclusive": [1, 1000],
        "checked_witness_count": len(rows),
        "complete_source_reconstruction_equal": True,
        "literal_guard_equals_pinned_H1_up_to_whitespace": True,
        "all_natural_side_conditions_and_exact_identities": True,
        "independent_method": independent["method"],
        "independent_witness_difference_count": len(differing),
        "independent_witness_differing_n": differing,
        "first_candidate_witness": rows[0],
        "last_candidate_witness": rows[-1],
        "scoped_numeric_resource_options": {"maxHeartbeats": 4000000, "maxRecDepth": 4096},
        "finite_options_not_kernel_bypasses": True,
        "credits_preserved": {"prior_finite_verification_and_reduction": "@prathameshnium", "statement": "@Interne52105110"},
        "lint_execution_performed_by_this_script": False,
        "lean_run_performed": False,
        "novelty_claim": False,
        "parent_conjecture_closed": False,
    }
    out = Path(__file__).with_name("CANDIDATE_CHECK.json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "independent_witness_differing_n"}, indent=2))


if __name__ == "__main__":
    main()
