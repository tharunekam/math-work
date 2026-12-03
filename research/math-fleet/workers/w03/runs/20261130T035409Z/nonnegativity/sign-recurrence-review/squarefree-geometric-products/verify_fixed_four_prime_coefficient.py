#!/usr/bin/env python3
"""Exactly one structural endpoint, 1155 at degree 77; no range search."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json
from math import prod


PRIMES = (3, 5, 7, 11)
TARGET = 77


def divisors_with_mobius(primes):
    result = []
    for size in range(len(primes) + 1):
        for subset in combinations(primes, size):
            result.append((prod(subset), (-1) ** size))
    return sorted(result)


def euler_series(primes, degree, include_one=False, overall_sign=1):
    """Integer truncated product (1-x^e)^(overall_sign*mu(e))."""
    coefficients = [1] + [0] * degree
    for divisor, mu in divisors_with_mobius(primes):
        if (divisor == 1 and not include_one) or divisor > degree:
            continue
        exponent = overall_sign * mu
        if exponent == 1:
            for n in range(degree, divisor - 1, -1):
                coefficients[n] -= coefficients[n - divisor]
        else:
            assert exponent == -1
            for n in range(divisor, degree + 1):
                coefficients[n] += coefficients[n - divisor]
    return coefficients


def three_prime_numerator(primes):
    p, q, r = primes
    degree = p * (q - 1) + q * (r - 1) + r * (p - 1)
    coefficients = [0] * (degree + 1)
    for a, b, c in product(range(q), range(r), range(p)):
        coefficients[p * a + q * b + r * c] += 1
    assert coefficients == coefficients[::-1]
    assert sum(coefficients) == p * q * r
    assert degree < p * q * r
    return coefficients


def positive_formula_coefficient(primes, n):
    if not primes:
        return int(n == 0)
    if len(primes) == 1:
        return int(n % primes[0] == 0)
    if len(primes) == 2:
        p, q = primes
        return sum(1 for a in range(q) if n >= p * a and (n - p * a) % q == 0)
    assert len(primes) == 3
    numerator = three_prime_numerator(primes)
    residue = n % prod(primes)
    return numerator[residue] if residue < len(numerator) else 0


def main():
    numerator = three_prime_numerator(PRIMES[:3])
    assert len(numerator) == 57
    u105 = lambda n: numerator[n % 105] if n % 105 < len(numerator) else 0
    needed = {n: u105(n) for n in (77, 66, 55, 44, 33, 22, 11, 0)}
    assert [needed[n] for n in (77, 66, 55, 22, 11, 0)] == [0, 0, 0, 3, 1, 1]
    # mu(105)=-1, so C105 has exponents -mu(e), including e=1.
    c105 = euler_series(PRIMES[:3], 7, include_one=True, overall_sign=-1)
    assert c105 == [1, 1, 1, 0, 0, -1, -1, -2]
    terms = [{"j": j, "C105_coefficient": coefficient,
              "U105_degree": TARGET - 11 * j,
              "U105_coefficient": u105(TARGET - 11 * j),
              "product": coefficient * u105(TARGET - 11 * j)}
             for j, coefficient in enumerate(c105)]
    obstruction = sum(row["product"] for row in terms)
    assert obstruction == -6
    assert euler_series(PRIMES, TARGET)[TARGET] == obstruction

    rows = []
    weighted = F(0)
    normalizer = prod((F(p + 1, p) for p in PRIMES), start=F(1))
    for divisor, _ in divisors_with_mobius(PRIMES):
        support = tuple(p for p in PRIMES if divisor % p == 0)
        literal = euler_series(support, TARGET)[TARGET]
        geometric = (positive_formula_coefficient(support, TARGET)
                     if len(support) <= 3 else obstruction)
        assert literal == geometric
        weighted += F(literal, divisor)
        rows.append({"divisor": divisor, "prime_support": list(support),
                     "U_coefficient": literal,
                     "weighted_contribution": str(F(literal, divisor)),
                     "two_methods_match": True})
    assert len(rows) == 16
    assert weighted == F(522, 1155)
    assert normalizer == F(2304, 1155)
    mean = weighted / normalizer
    assert mean == F(29, 128) > 0
    assert [row["divisor"] for row in rows if row["U_coefficient"] < 0] == [1155]

    result = {
        "status": "PASS_FIXED_ENDPOINT",
        "repository": "tharunekam/open-math-agents",
        "target": {"modulus": 1155, "degree": 77, "primes": list(PRIMES)},
        "three_prime_numerator": {"primes": [3, 5, 7], "degree": 56,
                                  "reciprocal": True, "sum_of_coefficients": sum(numerator),
                                  "needed_U105_coefficients": {str(n): needed[n] for n in needed}},
        "C105_coefficients_through_degree_seven": c105,
        "adjunction_coefficient_terms": terms,
        "individual_U1155_coefficient": obstruction,
        "divisor_rows": rows,
        "unnormalized_weighted_sum": str(weighted),
        "normalizer": str(normalizer),
        "normalized_U_mean_coefficient": str(mean),
        "discovery_method": "Exact adjunction and finite numerator support; target fixed before this computation",
        "modulus_or_degree_search": False,
        "first_negative_degree_claim": False,
        "universal_average_positivity_claim": False,
        "full_H_or_catalogue_sign_computed": False,
        "quarter_inequality_computed": False,
        "lean_invoked": False,
        "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    output = Path(__file__).resolve().with_name("FIXED_FOUR_PRIME_CERTIFICATE.json")
    if output.exists():
        assert output.read_bytes() == raw
    else:
        with output.open("xb") as stream:
            stream.write(raw)
    print(json.dumps({"status": result["status"], "individual_coefficient": obstruction,
                      "weighted_U_coefficient": str(mean),
                      "certificate_sha256": sha256(raw).hexdigest()}, sort_keys=True))


if __name__ == "__main__":
    main()
