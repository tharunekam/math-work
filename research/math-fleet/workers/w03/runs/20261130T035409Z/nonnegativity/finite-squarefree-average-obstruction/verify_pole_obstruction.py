#!/usr/bin/env python3
"""Certify one explicit finite-V pole obstruction, using integers only.

This checks the arithmetic in the proof. It does not compute any V_L
coefficient or replace the ordinary proof of the analytic inequalities.
The output path is relative to this file, independent of the working directory.
"""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import json


PRIMES = (7, 13, 17, 23, 37, 43, 47, 53)
HERE = Path(__file__).resolve().parent


def rational(q):
    q = Fraction(q)
    return {"numerator": q.numerator, "denominator": q.denominator}


def is_prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))


def main():
    assert len(PRIMES) == len(set(PRIMES)) == 8
    assert all(is_prime(p) for p in PRIMES)
    assert all(p % 5 in (2, 3) for p in PRIMES)
    assert sum(p % 5 == 2 for p in PRIMES) == 4
    assert sum(p % 5 == 3 for p in PRIMES) == 4
    d = prod(PRIMES)
    assert d == 141013943161 and d % 5 == 1
    k = (d - 1) // 5
    assert k == 28202788632 and 5 * k == d - 1 and gcd(k, d) == 1

    divisors = []
    proper_even = proper_odd = 0
    for size in range(len(PRIMES) + 1):
        for subset in combinations(PRIMES, size):
            a = prod(subset)
            parity = size % 2
            assert (a % 5 in (1, 4)) if parity == 0 else (a % 5 in (2, 3))
            divisors.append(a)
            if a != d:
                if parity:
                    proper_odd += 1
                else:
                    proper_even += 1
    assert len(divisors) == len(set(divisors)) == 256
    assert (proper_even, proper_odd) == (127, 128)

    divisor_sum = sum((Fraction(1, a) for a in divisors), Fraction())
    euler_product = prod((Fraction(p + 1, p) for p in PRIMES), start=Fraction(1))
    assert divisor_sum == euler_product == Fraction(29955391488, 20144849023)
    relative_error_bounds = [Fraction(44, 35 * b) for b in divisors if b > 1]
    assert all(0 < u < 1 for u in relative_error_bounds)
    error_sum = sum(relative_error_bounds, Fraction())
    assert error_sum == Fraction(44, 35) * (divisor_sum - 1)
    assert error_sum == Fraction(86332773692, 141013943161)
    assert error_sum < Fraction(2, 3)

    # Golden ratio > 8/5 follows from sqrt(5) > 11/5.
    assert 5 * 25 > 11 * 11
    left = 8 ** 128
    right = 6000 * d * d * 5 ** 128
    assert left > right
    derivative_upper_bound = Fraction(3 * d * d * 5 ** 128, 8 ** 128)
    assert derivative_upper_bound < Fraction(1, 2000)

    record = {
        "scope": "Integer arithmetic supporting an ordinary finite-V pole proof; no coefficient scan or Lean claim.",
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "primes": list(PRIMES),
        "primality_method": "trial divisibility through isqrt(p), only the eight named primes",
        "modulus": d,
        "primitive_root_numerator": k,
        "gcd": gcd(k, d),
        "proper_even_subset_count": proper_even,
        "proper_odd_subset_count": proper_odd,
        "divisor_sum_D": rational(divisor_sum),
        "relative_chord_error_sum_bound": rational(error_sum),
        "relative_chord_error_sum_is_below_two_thirds": True,
        "finite_product_perturbation_factor_is_below": 3,
        "exact_integer_comparison": {
            "left_8_to_128": left,
            "right_6000_d_squared_5_to_128": right,
            "positive_difference": left - right,
        },
        "rational_upper_bound_for_d_abs_Phi_derivative": rational(derivative_upper_bound),
        "rational_upper_bound_is_below_one_over_2000": True,
        "analytic_ingredients_checked_in_proof_not_by_this_script": [
            "Möbius product derivative at a primitive root",
            "2 sin(pi/5)>1, 2 sin(2pi/5)/(2 sin(pi/5))=(1+sqrt(5))/2",
            "pi<22/7 and |exp(it)-1|<=|t|",
            "finite-product inequality product(1-u)>=1-sum(u)",
            "eventual nonnegative tail implies radial pole modulus bound",
        ],
    }
    target = HERE / "POLE_OBSTRUCTION_CERTIFICATE.json"
    target.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    print(json.dumps({
        "verdict": "PASS",
        "modulus": d,
        "divisors_checked": len(divisors),
        "strict_derivative_bound": "d*abs(Phi_d'(zeta)) < 1/2000",
        "output": target.name,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
