#!/usr/bin/env python3
"""Independent scoped accounting checks; no full coefficient replay.

This does not import or execute either author engine, enumerate partitions,
or reconstruct the degree-53/106 squarefree means. It validates source bytes,
prime inventory, all rational reductions, normalizers, and Q4 reconciliation.
"""

from fractions import Fraction
from hashlib import sha1, sha256
from math import prod
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
MANIFEST_SHA = "f74a5775ceaa55f4b97fac515d323e622df9500a630684cb6f37ee84de546771"
Q4_BLOB = "b9619a930f3a03da8df0fda9ae858e2fba89f699"


def hashes(path):
    raw = path.read_bytes()
    return {
        "bytes": len(raw),
        "sha256": sha256(raw).hexdigest(),
        "git_blob_sha1": sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def check_bound(path, bound):
    actual = hashes(path)
    for key in ("bytes", "sha256", "git_blob_sha1"):
        if key in bound:
            assert actual[key] == bound[key], (path, key)
    return actual


def sieve(limit):
    keep = [True] * (limit + 1)
    keep[:2] = [False, False]
    for p in range(2, limit + 1):
        if keep[p]:
            for k in range(p * p, limit + 1, p):
                keep[k] = False
    return [p for p in range(2, limit + 1) if keep[p]]


def main():
    manifest_path = PACKET / "MANIFEST.json"
    assert hashes(manifest_path)["sha256"] == MANIFEST_SHA
    manifest = json.loads(manifest_path.read_text())
    source_bindings = []
    for row in manifest["files"]:
        source_bindings.append({"path": row["path"], **check_bound(PACKET / row["path"], row)})

    # Exactly the two documented publication/scratch layouts.
    common = PACKET.parents[1]
    candidates = [common, common / "nonnegativity-research"]
    valid = [p for p in candidates if (p / "w10-counterexample-106-input.json").is_file()]
    assert len(valid) == 1
    research = valid[0]
    input_bindings = []
    for row in manifest["input_bindings"]:
        rel = row["workspace_relative_path"]
        if rel.startswith("sign-recurrence-review/"):
            path = PACKET.parent / rel.removeprefix("sign-recurrence-review/")
        else:
            assert rel.startswith("nonnegativity-research/")
            path = research / rel.removeprefix("nonnegativity-research/")
        input_bindings.append({"project_path": rel, **check_bound(path, row)})

    result = json.loads((PACKET / "FULL_COEFFICIENT_106_RESULT.json").read_text())
    q4_path = research / "w10-counterexample-106-input.json"
    q4_source = json.loads(q4_path.read_text())
    assert hashes(q4_path)["git_blob_sha1"] == Q4_BLOB
    old_review = json.loads((research / "independent_review" / "COMPLETE_FOURTH_106_REVIEW.json").read_text())
    q4 = Fraction(**dict(zip(("numerator", "denominator"),
                           (q4_source["exact_E4"]["numerator"], q4_source["exact_E4"]["denominator"]))))
    assert q4 == Fraction(old_review["exact_fourth_order_component"]["numerator"],
                          old_review["exact_fourth_order_component"]["denominator"])
    assert q4_source["n"] == old_review["n"] == 106
    assert q4_source["partition_count"] == old_review["partition_count"] == 8505
    assert q4 == Fraction(result["known_complete_Q4_106"]) < 0

    normalizer_checks = []
    for n, count in ((53, 16), (106, 27)):
        row = result["normalizers"][str(n)]
        ps = sieve(n)
        assert len(ps) == count and ps == row["primes"]
        primorial = prod(ps)
        pplus = prod(p + 1 for p in ps)
        assert primorial == int(row["primorial"])
        assert n * primorial == int(row["M_n"])
        assert pplus == int(row["product_p_plus_one"])
        assert n * pplus == int(row["catalogue_scale_n_product_p_plus_one"])
        assert Fraction(pplus, primorial) == Fraction(row["D_n"])
        assert Fraction(pplus, primorial) / Fraction(3, 2) == Fraction(row["odd_D_n"])
        square_primes = [p for p in ps if (n * primorial) % (p * p) == 0]
        assert square_primes == ([53] if n == 53 else [2, 53])
        assert all((n * primorial) % (p ** 3) for p in ps)
        normalizer_checks.append({"degree": n, "prime_count": count,
                                  "square_primes": square_primes,
                                  "integer_scale": str(n * pplus)})

    cutoff_checks = []
    for n, cutoffs in ((106, (10, 13)), (53, (7, 11))):
        for cutoff in cutoffs:
            small = [p for p in sieve(n) if p <= cutoff]
            large = [p for p in sieve(n) if p > cutoff]
            assert all(p * q > n for i, p in enumerate(large) for q in large[i + 1:])
            cutoff_checks.append({"degree": n, "cutoff": cutoff,
                                  "small_core_count": 2 ** len(small),
                                  "large_prime_count": len(large)})

    h53 = Fraction(result["squarefree_H_53"])
    h106 = Fraction(result["squarefree_H_106"])
    e53 = h53
    expected_terms = [
        (1, 106, (), h106),
        (2, 53, (2,), -3 * h53),
        (53, 2, (53,), Fraction(1, 2)),
        (106, 1, (2, 53), Fraction()),
    ]
    assert [a for a in range(1, 107) if 106 % a == 0] == [row[0] for row in expected_terms]
    contributions = []
    for actual, (a, lower, forced, conditional) in zip(result["degree_106_prime_power_terms"], expected_terms):
        assert actual["dilation"] == a and actual["degree"] == lower
        assert actual["forced_primes"] == list(forced)
        assert Fraction(actual["conditional_H"]) == conditional
        prefactor = Fraction(1, a * prod(p + 1 for p in forced))
        assert prefactor == Fraction(actual["prefactor"])
        term = prefactor * conditional
        assert term == Fraction(actual["contribution"])
        contributions.append(term)
    e106 = sum(contributions, Fraction())
    assert e106 == h106 - e53 / 2 + Fraction(1, 5724)
    assert e106 == Fraction(result["full_e_106"]) > 0
    assert e53 == Fraction(result["full_e_53"]) > 0
    assert e106 - h106 == Fraction(result["degree_106_prime_power_correction"]) < 0
    a53, a106 = 3 * e53, h106 + Fraction(1, 5724)
    assert a53 == Fraction(result["odd_squarefree_H_53"])
    assert h106 == Fraction(result["odd_squarefree_H_106"])
    assert a53 == Fraction(result["full_odd_A_53"])
    assert a106 == Fraction(result["full_odd_A_106"])
    assert a106 == e106 + e53 / 2
    defect = a106 - a53 / 4
    assert defect == e106 - e53 / 4
    assert defect == Fraction(result["actual_quarter_defect_A106_minus_A53_over4"]) > 0
    remainder = e106 - q4
    assert remainder == Fraction(result["complete_cross_order_remainder_e106_minus_Q4_106"])
    assert remainder > -q4 > 0

    integer_scalings = {}
    for n, e in ((53, e53), (106, e106)):
        scale = int(result["normalizers"][str(n)]["catalogue_scale_n_product_p_plus_one"])
        b = e * scale
        assert b.denominator == 1
        assert b == int(result[f"catalogue_b_{n}"])
        integer_scalings[str(n)] = str(b.numerator)

    audit = {
        "verdict": "PASS_scoped_source_and_scalar_accounting",
        "reviewer": "/root/integrality_review",
        "script_sha256": hashes(Path(__file__))["sha256"],
        "manifest_sha256": MANIFEST_SHA,
        "source_bindings": source_bindings,
        "input_bindings": input_bindings,
        "primary_Q4_commit": "4b975a949271ed3f354c75fb25891e224b587d54",
        "primary_Q4_git_blob": Q4_BLOB,
        "primary_Q4_blob_verified_by_connector_and_local_git_blob_hash": True,
        "normalizer_checks": normalizer_checks,
        "cutoff_checks": cutoff_checks,
        "scalar_results": {
            "e53": str(e53), "e106": str(e106), "A53": str(a53), "A106": str(a106),
            "quarter_defect": str(defect), "power_correction": str(e106 - h106),
            "known_Q4": str(q4), "all_other_even_orders": str(remainder),
            "catalogue_integer_scalings": integer_scalings,
        },
        "squarefree_means_recomputed": False,
        "author_engine_imported_or_executed": False,
        "fourth_order_partitions_reenumerated": False,
        "scope_limitation": "The two full squarefree coefficients remain supplied inputs to these scalar checks. Root owns their separate independent integer-core replay.",
        "lean_claim": False,
    }
    output = HERE / "INTEGRALITY_106_SCALAR_ACCOUNTING_RESULT.json"
    output.write_text(json.dumps(audit, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"verdict": audit["verdict"], "prime_counts": [16, 27],
                      "bound_files": len(source_bindings) + len(input_bindings),
                      "full_coefficient_replay": False, "output": output.name}, sort_keys=True))


if __name__ == "__main__":
    main()
