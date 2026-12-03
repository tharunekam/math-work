#!/usr/bin/env python3
"""Independent exact-source and integer-arithmetic review; never invokes Lean."""
from hashlib import sha1, sha256
from math import isqrt
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
AUTHOR = ROOT / "a352632_finite"
OUT = Path(__file__).resolve().parent
EXPECTED_PROOF = "c601888ba2ab0c390f4d023c885794ffaeda629ca6eeae4a1d26f046b5d0c258"
EXPECTED_WITNESSES = "c0b26304e3664983672a2836ea0940f726b326297bb7a2651f77b698b831bdc9"
PROOF_SOURCE_COMMIT = "d98a7773040110c6919231dd0a0d5f8b86dfcd6a"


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
    admission = read_json(ROOT / "a352632_admission/ADMISSION.json")
    assert admission["main_commit"] == "2956822de1953b6d2153a08213e2e667b7176910"
    assert admission["repository"] == "tharunekam/open-math-agents"
    proof_identity_path = ROOT / "a352632_publication/PROOF_SOURCE_IDENTITY.json"
    proof_identity = read_json(proof_identity_path)
    assert proof_identity["proof_source_commit"] == PROOF_SOURCE_COMMIT
    assert proof_identity["statement_source_commit"] == admission["main_commit"]
    assert proof_identity["reduction_source_commit"] == admission["main_commit"]
    assert proof_identity["path"] == "proofs/oeis-a352632.R1.H1.lean"
    assert proof_identity["sha256"] == EXPECTED_PROOF
    assert proof_identity["git_blob"] == "93cbf7a9a8f14fc1a6b31c00e1259b0473c910de"
    assert proof_identity["source_readback_confirmed"] is True
    assert proof_identity["single_added_file_confirmed"] is True
    source_records = {}
    for kind in ("reduction", "statement"):
        raw = (ROOT / "a352632_admission" / (kind.upper() + ".lean")).read_bytes()
        binding = admission["source_" + kind]
        assert digest(raw) == binding["sha256"]
        assert git_blob(raw) == binding["git_blob"]
        assert raw == (AUTHOR / ("pinned_" + kind + ".lean")).read_bytes()
        source_records[kind] = binding
    reduction = (AUTHOR / "pinned_reduction.lean").read_text()
    literal = reduction.split("def H1 : Prop :=\n", 1)[1].split("\n\n/--", 1)[0].strip()
    assert literal == (
        "∀ n : ℕ, n ≤ 200 →\n"
        "    (0 < n →\n"
        "    ∃ a b c d : ℕ, 0 < a ∧ (a + b) * (a + 2 * b) + c ^ 4 + 2 * d ^ 4 = n)"
    )
    proof = (AUTHOR / "proof.lean").read_bytes()
    witness_bytes = (AUTHOR / "witnesses.json").read_bytes()
    assert digest(proof) == EXPECTED_PROOF
    assert len(proof) == 10641
    assert git_blob(proof) == "93cbf7a9a8f14fc1a6b31c00e1259b0473c910de"
    assert digest(witness_bytes) == EXPECTED_WITNESSES
    data = read_json(AUTHOR / "witnesses.json")
    assert data["target"] == "oeis-a352632.R1.H1"
    assert data["range"] == {"minimum": 1, "maximum": 200, "inclusive": True}
    rows = data["witnesses"]
    assert len(rows) == 200
    assert [r["n"] for r in rows] == list(range(1, 201))
    for row in rows:
        assert set(row) == {"n", "a", "b", "c", "d"}
        assert all(type(v) is int and v >= 0 for v in row.values())
        n, a, b, c, d = (row[k] for k in ("n", "a", "b", "c", "d"))
        assert a > 0
        assert (a + b) * (a + 2 * b) + c**4 + 2 * d**4 == n

    prefix = (
        "import OMAReductions.R_oeis_a352632_R1\n\n"
        "/-! Explicit witnesses for every positive n at most 200.\n"
        "Each tuple has positive a and natural b,c,d; ordinary arithmetic\n"
        "normalization proves the required polynomial identity. -/\n\n"
        "theorem OMA.solution : OMA.R_oeis_a352632_R1.H1 := by\n"
        "  intro n hmax hpos\n"
        "  have hmin : 1 ≤ n := by omega\n"
        "  interval_cases n\n"
    )
    branches = "".join(
        f"  · exact ⟨{r['a']}, {r['b']}, {r['c']}, {r['d']}, by norm_num⟩ -- n = {r['n']}\n"
        for r in rows
    )
    assert proof == (prefix + branches).encode(), "whole-file reconstruction mismatch"
    guard = (
        "example : ∀ n : ℕ, n ≤ 200 → 0 < n →\n"
        "    ∃ a b c d : ℕ,\n"
        "      0 < a ∧ (a + b) * (a + 2 * b) + c ^ 4 + 2 * d ^ 4 = n :=\n"
        "  _root_.OMA.solution\n"
    )
    assert (AUTHOR / "literal_guard.lean.txt").read_bytes() == guard.encode()

    # Independent search: subtract quartic terms, then factor the residual.
    # u=a+b, v=a+2b gives 1<=u<=v<2u; conversely a=2u-v>0, b=v-u>=0.
    # Residual factorization avoids the author's bounded a,b enumeration.
    alternatives = []
    for n in range(1, 201):
        found = None
        for d in range(3, -1, -1):
            for c in range(3, -1, -1):
                residual = n - c**4 - 2 * d**4
                if residual <= 0:
                    continue
                for u in range(isqrt(residual), 0, -1):
                    v, remainder = divmod(residual, u)
                    if remainder == 0 and u <= v < 2 * u:
                        a, b = 2 * u - v, v - u
                        assert a > 0 and b >= 0
                        assert a + b == u and a + 2 * b == v
                        assert (a + b) * (a + 2 * b) + c**4 + 2 * d**4 == n
                        found = [n, a, b, c, d, u, v, residual]
                        break
                if found:
                    break
            if found:
                break
        assert found is not None, f"no independent witness for n={n}"
        alternatives.append(found)
    different = sum(
        tuple(alt[1:5]) != tuple(row[k] for k in ("a", "b", "c", "d"))
        for alt, row in zip(alternatives, rows)
    )
    enumeration = {
        "method": "subtract quartic terms in descending order, factor residual under 1 <= u <= v < 2u",
        "columns": ["n", "a", "b", "c", "d", "u", "v", "residual"],
        "covered_range": [1, 200],
        "witness_count": len(alternatives),
        "different_from_author": different,
        "witnesses": alternatives,
    }
    enum_path = OUT / "INDEPENDENT_ENUMERATION.json"
    enum_path.write_text(json.dumps(enumeration, separators=(",", ":")) + "\n")
    report = {
        "schema_version": 1,
        "verdict": "pass",
        "scope": "independent source, finite arithmetic and whole-file static review; no Lean execution",
        "repository": admission["repository"],
        "target": "oeis-a352632.R1.H1",
        "statement_source_commit": admission["main_commit"],
        "proof_source_commit": PROOF_SOURCE_COMMIT,
        "proof_source_identity_sha256": digest(proof_identity_path.read_bytes()),
        "proof_commit_binding": "Controller authenticated immutable source-file readback and one-file comparison; this reviewer independently verified the exact local proof bytes and Git blob without a redundant remote read.",
        "sources": source_records,
        "proof_sha256": digest(proof),
        "proof_git_blob": git_blob(proof),
        "proof_bytes": len(proof),
        "witnesses_sha256": digest(witness_bytes),
        "literal_guard_sha256": digest(guard.encode()),
        "exact_original_H1": True,
        "positive_a_all_cases": True,
        "all_natural_coordinates": True,
        "all_200_identities_pass": True,
        "whole_file_reconstructed": True,
        "zero_case": "vacuous because H1 requires 0 < n before an existential witness",
        "first_witness": rows[0],
        "last_witness": rows[-1],
        "independent_method": enumeration["method"],
        "independent_witness_count": len(alternatives),
        "different_independent_witnesses": different,
        "independent_enumeration_sha256": digest(enum_path.read_bytes()),
        "complete_box_reason": "a^2 <= n gives a <= 14; (a+b)(a+2b) >= (b+1)(2b+1) and its value at b=10 is 231, so b <= 9; c^4 <= 200 and 2d^4 <= 200 give c,d <= 3.",
        "lean_run_performed": False,
        "kernel_acceptance_observed": False,
        "remaining_gates": [
            "Actual hosted unmodified official checker must accept these exact proof bytes with the original root-qualified H1 guard and only allowed transitive axioms.",
            "Publication and acceptance require the owner protocol's exact-head official PR check and merge evidence."
        ],
        "limits": ["No H2 or unbounded parent proof is established.", "The imported parent placeholder must not occur among the actual theorem's transitive axioms."]
    }
    (OUT / "REVIEW.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"verdict": "pass", "witness_count": 200, "different_independent_witnesses": different,
                      "proof_sha256": digest(proof), "independent_enumeration_sha256": digest(enum_path.read_bytes())}, indent=2))


if __name__ == "__main__":
    main()
