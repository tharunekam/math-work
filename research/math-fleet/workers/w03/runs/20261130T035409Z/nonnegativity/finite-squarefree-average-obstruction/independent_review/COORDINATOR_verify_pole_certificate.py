#!/usr/bin/env python3
"""Independent arithmetic and provenance binding for one eight-prime pole witness."""

from fractions import Fraction as Q
from hashlib import sha256, sha1
from math import gcd, prod
from pathlib import Path
import json


ROOT = Path(__file__).resolve().parent.parent
PRIMES = (7, 13, 17, 23, 37, 43, 47, 53)
EXPECTED_MANIFEST = "ec6d5eac923d7a9e0e96d45f469a0b4fc3c34a6e7d89f7363829ec86c075a300"


def identity(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": sha256(data).hexdigest(),
            "git_blob": sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def rational(q):
    return {"numerator": q.numerator, "denominator": q.denominator}


def main():
    manifest_data = (ROOT / "MANIFEST.json").read_bytes()
    assert sha256(manifest_data).hexdigest() == EXPECTED_MANIFEST
    manifest = json.loads(manifest_data)
    for expected in manifest["files"]:
        got = identity(ROOT / expected["path"])
        assert got["bytes"] == expected["bytes"] and got["sha256"] == expected["sha256"]
    assert identity(ROOT / "inputs/W07_REPEATED_ONES_AND_CORRELATION_BARRIERS.md")["git_blob"] == "8f59cecca33508c9165bd4ac20875608c3406482"
    assert identity(ROOT / "inputs/W10_FINITE_MODULUS_OBSTRUCTION.md")["git_blob"] == "c122a7dc9869613d92bfe1e3cecd7e3921570271"
    certificate = json.loads((ROOT / "POLE_OBSTRUCTION_CERTIFICATE.json").read_bytes())
    assert certificate["source_sha256"] == identity(ROOT / "verify_pole_obstruction.py")["sha256"]
    assert tuple(certificate["primes"]) == PRIMES

    # The named numbers are <=53, so a composite would have a prime factor
    # among 2,3,5,7. This is independent of the author's isqrt loop.
    assert len(set(PRIMES)) == 8 and all(2 <= p <= 53 for p in PRIMES)
    assert all(p == q or p % q != 0 for p in PRIMES for q in (2, 3, 5, 7))
    d = prod(PRIMES)
    assert d == certificate["modulus"] == 141013943161
    k, remainder = divmod(d - 1, 5)
    assert remainder == 0 and k == certificate["primitive_root_numerator"] == 28202788632
    assert gcd(k, d) == certificate["gcd"] == 1
    assert d - 5 * k == 1

    # Count residue and parity classes by eight finite group-algebra updates,
    # rather than enumerating the 256 divisors in the author's certificate.
    states = {(0, 1): 1}
    for p in PRIMES:
        assert p % 5 in (2, 3)
        updated = dict(states)
        for (parity, residue), count in states.items():
            key = (1 - parity, residue * p % 5)
            updated[key] = updated.get(key, 0) + count
        states = updated
    assert sum(states.values()) == 256
    assert all(residue in ((1, 4) if parity == 0 else (2, 3))
               for parity, residue in states)
    proper = dict(states)
    proper[(0, d % 5)] -= 1
    proper_even = sum(n for (parity, _), n in proper.items() if parity == 0)
    proper_odd = sum(n for (parity, _), n in proper.items() if parity == 1)
    assert proper_even == certificate["proper_even_subset_count"] == 127
    assert proper_odd == certificate["proper_odd_subset_count"] == 128

    D = Q(prod(p + 1 for p in PRIMES), d)
    assert rational(D) == certificate["divisor_sum_D"]
    assert D == Q(29955391488, 20144849023)
    error = Q(44, 35) * (D - 1)
    assert error == Q(86332773692, 141013943161)
    assert rational(error) == certificate["relative_chord_error_sum_bound"]
    assert 3 * error.numerator < 2 * error.denominator
    maximum_single_error = Q(44, 35 * min(PRIMES))
    assert maximum_single_error < 1
    perturbation_upper_bound = 1 / (1 - error)
    assert perturbation_upper_bound < 3
    assert 125 > 121  # sqrt(5)>11/5, hence golden ratio>8/5.

    left = 8 ** 128
    right = 6000 * d * d * 5 ** 128
    comparison = certificate["exact_integer_comparison"]
    assert comparison == {"left_8_to_128": left,
                          "right_6000_d_squared_5_to_128": right,
                          "positive_difference": left - right}
    assert left > right
    upper = Q(3 * d * d * 5 ** 128, 8 ** 128)
    assert rational(upper) == certificate["rational_upper_bound_for_d_abs_Phi_derivative"]
    assert upper < Q(1, 2000)

    result = {
        "status": "PASS_INDEPENDENT_EIGHT_PRIME_ARITHMETIC_AND_BINDING",
        "repository": "tharunekam/open-math-agents",
        "proof_sha256": identity(ROOT / "FINITE_SQUAREFREE_AVERAGE_OBSTRUCTION.md")["sha256"],
        "manifest_sha256": EXPECTED_MANIFEST,
        "author_certificate_sha256": identity(ROOT / "POLE_OBSTRUCTION_CERTIFICATE.json")["sha256"],
        "reviewer_script_sha256": identity(Path(__file__))["sha256"],
        "modulus": d,
        "primitive_numerator": k,
        "proper_divisor_residue_parity_counts": {f"{parity}:{residue}": count
                                                  for (parity, residue), count in sorted(proper.items())},
        "proper_even_count": proper_even,
        "proper_odd_count": proper_odd,
        "D": rational(D),
        "relative_error_sum": rational(error),
        "maximum_single_error_bound": rational(maximum_single_error),
        "exact_product_perturbation_bound": rational(perturbation_upper_bound),
        "derivative_rational_upper_bound": rational(upper),
        "strict_bound": "d*abs(Phi_d'(zeta))<1/2000",
        "both_input_snapshots_match_cited_git_blobs": True,
        "character_count_method": "Eight updates on parity and residue classes, not divisor enumeration",
        "author_code_imported": False,
        "old_ten_prime_certificate_recomputed": False,
        "cyclotomic_coefficients_computed": False,
        "prime_or_degree_range_search": False,
        "analytic_implications_verified_by_this_script": False,
        "lean_invoked": False,
        "author_files_modified": False,
    }
    raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    output = Path(__file__).resolve().with_name("COORDINATOR_EIGHT_PRIME_REPLAY.json")
    if output.exists():
        assert output.read_bytes() == raw
    else:
        with output.open("xb") as stream:
            stream.write(raw)
    print(json.dumps({"status": result["status"], "modulus": d,
                      "proper_parity_counts": [proper_even, proper_odd],
                      "result_sha256": sha256(raw).hexdigest()}, sort_keys=True))


if __name__ == "__main__":
    main()
