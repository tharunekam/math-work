#!/usr/bin/env python3
"""Independent finite arithmetic/source review for A343411 H1; no Lean invocation."""
from hashlib import sha1, sha256
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
AUTHOR = ROOT / "a343411_finite"
OUT = Path(__file__).resolve().parent
EXPECTED_PROOF = "3d94ca4f2fe793fc459fd526a780c2788ee97a5af2f8c2c63c061da82bc01e6f"
EXPECTED_WITNESSES = "51f717a67130ef08d9646a48aa1be18a4c2189abaa45c4710dd22861d8025d6a"
PROOF_SOURCE_COMMIT = "8dff49d65f710fc5142ddf2c9920fb019134f5c9"


def digest(data):
    return sha256(data).hexdigest()


def git_blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        assert key not in result, "duplicate JSON key"
        result[key] = value
    return result


def read_json(path):
    return json.loads(path.read_text(), object_pairs_hook=unique_keys)


def main():
    admission = read_json(ROOT / "a343411_admission/ADMISSION.json")
    assert admission["main_commit"] == "a2e84e16313577c6f3c368337a65aff55477d991"
    assert admission["repository"] == "tharunekam/open-math-agents"
    identity_path = ROOT / "a343411_publication/PROOF_SOURCE_IDENTITY.json"
    identity = read_json(identity_path)
    assert identity["repository"] == admission["repository"]
    assert identity["proof_source_commit"] == PROOF_SOURCE_COMMIT
    assert identity["statement_source_commit"] == identity["reduction_source_commit"] == admission["main_commit"]
    assert identity["path"] == "proofs/oeis-a343411.R1.H1.lean"
    assert identity["sha256"] == EXPECTED_PROOF
    assert identity["git_blob"] == "62312e03117952479fe7d23923831a491ba3a50a"
    assert identity["exact_source_readback"] is True and identity["one_added_file_diff"] is True
    source_records = {}
    for kind in ("reduction", "statement"):
        raw = (ROOT / "a343411_admission" / (kind.upper() + ".lean")).read_bytes()
        binding = admission["source_" + kind]
        assert digest(raw) == binding["sha256"]
        assert git_blob(raw) == binding["git_blob"]
        assert raw == (AUTHOR / ("pinned_" + kind + ".lean")).read_bytes()
        source_records[kind] = binding
    reduction = (AUTHOR / "pinned_reduction.lean").read_text()
    literal = reduction.split("def H1 : Prop :=\n", 1)[1].split("\n\n/--", 1)[0].strip()
    assert literal == (
        "∀ n : ℕ, n ≤ 200 →\n"
        "    (1 < n →\n"
        "    ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x ^ 3 + y ^ 3 / 2 + z ^ 3 / 3 + 2 ^ w = n)"
    )
    proof = (AUTHOR / "proof.lean").read_bytes()
    witness_bytes = (AUTHOR / "witnesses.json").read_bytes()
    assert digest(proof) == EXPECTED_PROOF and len(proof) == 10614
    assert git_blob(proof) == "62312e03117952479fe7d23923831a491ba3a50a"
    assert digest(witness_bytes) == EXPECTED_WITNESSES
    data = read_json(AUTHOR / "witnesses.json")
    assert data["target"] == "oeis-a343411.R1.H1"
    assert data["range"] == {"minimum": 2, "maximum": 200, "inclusive": True}
    rows = data["witnesses"]
    assert len(rows) == 199 and [r["n"] for r in rows] == list(range(2, 201))
    for row in rows:
        assert set(row) == {"n", "x", "y", "z", "w"}
        assert all(type(v) is int and v >= 0 for v in row.values())
        n, x, y, z, w = (row[k] for k in ("n", "x", "y", "z", "w"))
        assert x > 0 and y > 0 and z > 0
        qy, ry = divmod(y * y * y, 2)
        qz, rz = divmod(z * z * z, 3)
        assert y**3 == 2 * qy + ry and 0 <= ry < 2
        assert z**3 == 3 * qz + rz and 0 <= rz < 3
        assert (1 << w) == 2**w
        assert x * x * x + qy + qz + (1 << w) == n

    prefix = (
        "import OMAReductions.R_oeis_a343411_R1\n\n"
        "/-! Explicit witnesses for every n with 1 < n and n at most 200.\n"
        "The first three coordinates are positive; division is in the naturals.\n"
        "Ordinary arithmetic normalization verifies each closed identity. -/\n\n"
        "theorem OMA.solution : OMA.R_oeis_a343411_R1.H1 := by\n"
        "  intro n hmax hpos\n"
        "  have hmin : 2 ≤ n := by omega\n"
        "  interval_cases n\n"
    )
    branches = "".join(
        f"  · exact ⟨{r['x']}, {r['y']}, {r['z']}, {r['w']}, by norm_num⟩ -- n = {r['n']}\n"
        for r in rows
    )
    assert proof == (prefix + branches).encode(), "whole-file reconstruction mismatch"
    guard = (
        "example : ∀ n : ℕ, n ≤ 200 → 1 < n →\n"
        "    ∃ x y z w : ℕ,\n"
        "      0 < x ∧ 0 < y ∧ 0 < z ∧\n"
        "        x ^ 3 + y ^ 3 / 2 + z ^ 3 / 3 + 2 ^ w = n :=\n"
        "  _root_.OMA.solution\n"
    )
    assert (AUTHOR / "literal_guard.lean.txt").read_bytes() == guard.encode()

    # Separate method: two-sum lookup. Evaluate floors by counting positive
    # denominator-multiples, independently of the author's // operations.
    floor_pairs = {}
    for z in range(8, 0, -1):
        qz = len(range(3, z * z * z + 1, 3))
        for y in range(7, 0, -1):
            qy = len(range(2, y * y * y + 1, 2))
            floor_pairs.setdefault(qy + qz, (y, z, qy, qz))
    alternatives = []
    for n in range(2, 201):
        found = None
        for w in range(7, -1, -1):
            power = 1 << w
            for x in range(5, 0, -1):
                residual = n - x * x * x - power
                if residual in floor_pairs:
                    y, z, qy, qz = floor_pairs[residual]
                    assert x > 0 and y > 0 and z > 0 and w >= 0
                    assert x**3 + qy + qz + power == n
                    assert 2 * qy <= y**3 < 2 * (qy + 1)
                    assert 3 * qz <= z**3 < 3 * (qz + 1)
                    found = [n, x, y, z, w, qy, qz, power]
                    break
            if found:
                break
        assert found is not None, f"no independent witness for n={n}"
        alternatives.append(found)
    different = sum(
        tuple(alt[1:5]) != tuple(row[k] for k in ("x", "y", "z", "w"))
        for alt, row in zip(alternatives, rows)
    )
    enumeration = {
        "method": "two-sum: x^3+2^w paired with floor(y^3/2)+floor(z^3/3); floors counted as denominator-multiples; descending selections",
        "columns": ["n", "x", "y", "z", "w", "floor_y3_over_2", "floor_z3_over_3", "power_2w"],
        "covered_range": [2, 200],
        "witness_count": len(alternatives),
        "different_from_author": different,
        "witnesses": alternatives,
    }
    enum_path = OUT / "INDEPENDENT_ENUMERATION.json"
    enum_path.write_text(json.dumps(enumeration, separators=(",", ":")) + "\n")
    report = {
        "schema_version": 1,
        "verdict": "pass",
        "scope": "independent exact-source, finite arithmetic and whole-file static review; no Lean execution",
        "repository": admission["repository"],
        "target": "oeis-a343411.R1.H1",
        "statement_source_commit": admission["main_commit"],
        "proof_source_commit": PROOF_SOURCE_COMMIT,
        "proof_source_identity_sha256": digest(identity_path.read_bytes()),
        "proof_commit_binding": "Controller authenticated immutable source-file readback and one-file comparison; reviewer independently checked exact local bytes, SHA256 and Git blob without a redundant remote read.",
        "sources": source_records,
        "proof_sha256": digest(proof),
        "proof_git_blob": git_blob(proof),
        "proof_bytes": len(proof),
        "witnesses_sha256": digest(witness_bytes),
        "literal_guard_sha256": digest(guard.encode()),
        "exact_original_H1": True,
        "positive_x_y_z_all_cases": True,
        "all_coordinates_natural": True,
        "all_199_identities_pass": True,
        "every_floor_checked_by_quotient_remainder": True,
        "all_powers_checked_with_nonnegative_exponent": True,
        "whole_file_reconstructed": True,
        "zero_and_one_cases": "vacuous because the original implication requires 1 < n",
        "first_witness": rows[0],
        "last_witness": rows[-1],
        "independent_method": enumeration["method"],
        "independent_witness_count": len(alternatives),
        "different_independent_witnesses": different,
        "independent_enumeration_sha256": digest(enum_path.read_bytes()),
        "complete_box_reason": "x^3<=200 gives x<=5; floor(y^3/2)<=200 implies y^3<=401 and y<=7; floor(z^3/3)<=200 implies z^3<=602 and z<=8; 2^w<=200 gives w<=7.",
        "lean_run_performed": False,
        "kernel_acceptance_observed": False,
        "remaining_gates": [
            "Bind the new exact request to the reviewed proof source S; the already reviewed generic adapter is unchanged.",
            "Actual hosted unmodified official checker must accept the exact source, original root-qualified H1 guard and only allowed transitive axioms.",
            "Publication and acceptance require owner exact-head PR and merge evidence."
        ],
        "limits": ["No H2 or unbounded parent proof is established.", "The imported parent placeholder must not occur among the actual theorem's transitive axioms."]
    }
    (OUT / "REVIEW.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"verdict": "pass", "witness_count": len(rows), "different_independent_witnesses": different,
                      "proof_sha256": digest(proof), "independent_enumeration_sha256": digest(enum_path.read_bytes())}, indent=2))


if __name__ == "__main__":
    main()
