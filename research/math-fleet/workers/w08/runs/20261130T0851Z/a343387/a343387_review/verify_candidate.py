#!/usr/bin/env python3
"""Independent exact arithmetic and source audit of the finite A343387 H1.

Does not import or run the author's generator, invoke Lean, or modify the
candidate. Uses a separate sum-table/residual enumeration in addition to
direct Euclidean-division checks of all supplied witnesses.
"""

from hashlib import sha1, sha256
import json
from math import isqrt
from pathlib import Path


ROOT = Path(__file__).resolve().parent
CANDIDATE = ROOT.parent / "a343387_finite"
EXPECTED_SOURCE_SHA = "c57dbc9255ef9d6ee8562e415fd8ed78a59a00c1e1b775c18d994ff757045d40"
EXPECTED_WITNESS_SHA = "d7a7c58b6e74ebc9c11d3265c4269dfb8b5bade4345ad701985fda89ec8f0f6d"
EXPECTED_GUARD_SHA = "f15c25de35dc64f9b09154294d6b1d3f345cea53d85bf8514512de3b1b42cd45"


def digest(raw):
    return sha256(raw).hexdigest()


def git_blob(raw):
    return sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def arithmetic(n, x, y, z):
    assert all(type(v) is int for v in (n, x, y, z))
    assert 0 <= n <= 300 and x >= 0 and y > 0 and z > 0
    sx, sy, fourth_z = x * x, y * y, (z * z) * (z * z)
    qy, ry = divmod(sy, 2)
    qz, rz = divmod(fourth_z, 8)
    assert sy == 2 * qy + ry and 0 <= ry < 2
    assert fourth_z == 8 * qz + rz and 0 <= rz < 8
    assert sx + qy + qz == n
    return [sx, qy, qz]


def main():
    reduction = (ROOT / "REDUCTION.lean").read_bytes()
    statement = (ROOT / "STATEMENT.lean").read_bytes()
    assert git_blob(reduction) == "9563861c5338558bef8a9c225fdb885f276fcfc4"
    assert git_blob(statement) == "a773546f471c7b0256d5babbd204b1972e3fa094"
    expected_type = (
        "∀ n : ℕ, n ≤ 300 → ∃ x y z : ℕ, "
        "0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n"
    )
    assert "def H1 : Prop :=\n  " + expected_type + "\n" in reduction.decode()

    proof_raw = (CANDIDATE / "proof.lean").read_bytes()
    witness_raw = (CANDIDATE / "witnesses.json").read_bytes()
    guard_raw = (CANDIDATE / "literal_guard.lean.txt").read_bytes()
    assert digest(proof_raw) == EXPECTED_SOURCE_SHA
    assert digest(witness_raw) == EXPECTED_WITNESS_SHA
    assert digest(guard_raw) == EXPECTED_GUARD_SHA
    document = json.loads(witness_raw)
    assert document["target"] == "oeis-a343387.R1.H1"
    assert document["range"] == {"minimum": 0, "maximum": 300, "inclusive": True}
    rows = document["witnesses"]
    assert len(rows) == document["witness_count"] == 301
    assert [row["n"] for row in rows] == list(range(301))
    for row in rows:
        arithmetic(*(row[key] for key in ("n", "x", "y", "z")))

    header = (
        "import OMAReductions.R_oeis_a343387_R1\n\n"
        "/-! Explicit positive-y, positive-z witnesses for A343387's finite step,\n"
        "including both endpoints 0 and 300. Every closed arithmetic claim is\n"
        "checked by ordinary proof-producing normalization. -/\n\n"
        "theorem OMA.solution : OMA.R_oeis_a343387_R1.H1 := by\n"
        "  intro n hmax\n"
        "  interval_cases n\n"
    )
    branches = "".join(
        "  · exact ⟨{x}, {y}, {z}, by norm_num⟩ -- n = {n}\n".format(**row)
        for row in rows
    )
    assert proof_raw.decode() == header + branches
    guard = (
        "example : ∀ n : ℕ, n ≤ 300 → ∃ x y z : ℕ,\n"
        "    0 < y ∧ 0 < z ∧ x ^ 2 + y ^ 2 / 2 + z ^ 4 / 8 = n :=\n"
        "  _root_.OMA.solution\n"
    )
    assert guard_raw.decode() == guard

    # All summands are nonnegative; these bounds include every possible
    # representation of n <= 300, respecting the two floor divisions.
    assert 17 * 17 <= 300 < 18 * 18
    assert 24 * 24 <= 601 < 25 * 25
    assert 7 ** 4 <= 2407 < 8 ** 4
    sums = {}
    for x in range(isqrt(300) + 1):
        for y in range(1, isqrt(601) + 1):
            total = x * x + divmod(y * y, 2)[0]
            if total <= 300:
                sums.setdefault(total, (x, y))
    terms = [(z, divmod((z * z) * (z * z), 8)[0]) for z in range(1, 8)]
    independent = []
    for n in range(301):
        choices = [(n, *sums[n - term], z)
                   for z, term in reversed(terms) if n - term in sums]
        assert choices
        independent.append(choices[0])
        arithmetic(*choices[0])
    different = sum(
        tuple(row[k] for k in ("n", "x", "y", "z")) != other
        for row, other in zip(rows, independent)
    )
    assert different == 112
    assert independent == [tuple(row) for row in json.loads(
        (ROOT / "INDEPENDENT_ENUMERATION.json").read_text())["witnesses"]]

    report = {
        "verdict": "PASS_ARITHMETIC_AND_STATIC_SOURCE_REVIEW",
        "target": "oeis-a343387.R1.H1",
        "source_commit": "b93a7be5ef40895427fc122814ebf77d0d504e55",
        "reduction_path": "reductions/oeis-a343387.R1.lean",
        "reduction_git_blob": git_blob(reduction),
        "reduction_sha256": digest(reduction),
        "parent_statement_git_blob": git_blob(statement),
        "proof_sha256": digest(proof_raw),
        "proof_bytes": len(proof_raw),
        "witness_sha256": digest(witness_raw),
        "literal_guard_sha256": digest(guard_raw),
        "checker_sha256": digest(Path(__file__).read_bytes()),
        "literal_expected_type": expected_type,
        "checked_n_range_inclusive": [0, 300],
        "checked_witnesses": 301,
        "proof_branches_match_witnesses_in_order": True,
        "positive_y_and_z_in_all_cases": True,
        "natural_floor_divisions_verified_by_euclidean_remainders": True,
        "independent_enumeration_cases": 301,
        "independent_enumeration_missing": [],
        "independent_triples_differ_from_author": different,
        "zero_endpoint": {"triple": [0, 1, 1], "summands": [0, 0, 0]},
        "upper_endpoint": {"triple": [0, 1, 7], "summands": [0, 0, 300]},
        "candidate_uses_parent_main_or_H2": False,
        "parent_statement_contains_unproved_placeholder": True,
        "kernel_checked": False,
        "catalog_acceptance_claimed": False,
        "parent_conjecture_closed": False,
        "remote_mutations": False,
    }
    (ROOT / "REVIEW.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
