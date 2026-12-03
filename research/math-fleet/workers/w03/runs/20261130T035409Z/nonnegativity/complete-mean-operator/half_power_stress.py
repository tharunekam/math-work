#!/usr/bin/env python3
"""One prescribed full-power Gram entry: (4,102), at total degree 106."""
from fractions import Fraction as F
from math import prod, isqrt
from pathlib import Path
import json

TOTAL = 106
PAIR = (4, 102)
SMALL = (2, 3, 5, 7)
PRIMES = tuple(n for n in range(2, TOTAL + 1)
               if all(n % d for d in range(2, isqrt(n) + 1)))
LARGE = tuple(p for p in PRIMES if p not in SMALL)
DENOM = prod(p + 1 for p in PRIMES)
N = PAIR[1]
POW4 = [4 ** k for k in range(2 * N + 1)]


def mu_small(d):
    return (-1) ** sum(d % p == 0 for p in SMALL)


def half_series(b, sign, degree):
    # Integers are coefficients after replacing x by 4x.
    z = [0] + [
        -sign * sum(e * mu_small(e) for e in range(1, k + 1)
                    if b % e == 0 and k % e == 0) * (4 ** k // 2)
        for k in range(1, degree + 1)
    ]
    out = [1] + [0] * degree
    for n in range(1, degree + 1):
        numerator = sum(z[k] * out[n-k] for k in range(1, n + 1))
        out[n], remainder = divmod(numerator, n)
        assert remainder == 0
    return out


def multiply_sparse(a, factor, degree):
    out = [0] * (degree + 1)
    for k, coefficient in factor:
        for j in range(degree - k + 1):
            out[k+j] += coefficient * a[j]
    return out


CORES = tuple(d for d in range(1, prod(SMALL) + 1) if prod(SMALL) % d == 0)
CACHE = {b: (half_series(b, 1, N), half_series(b, -1, N)) for b in CORES}


def conditional_product(i, j, required):
    """E[1_(required subset D) G_D[i] G_D[j]], with i<every large prime."""
    assert i < min(LARGE)
    total = 0
    for b in CORES:
        if any(b % p for p in required):
            continue
        plus, minus = CACHE[b]
        short = plus[i] - minus[i]
        a, z = plus[:j+1], minus[:j+1]
        for p in LARGE:
            factor_a = [(0, p+1)] + [
                (p*k, minus[k] * 4 ** ((p-1)*k))
                for k in range(1, j//p + 1)]
            factor_z = [(0, p+1)] + [
                (p*k, plus[k] * 4 ** ((p-1)*k))
                for k in range(1, j//p + 1)]
            a = multiply_sparse(a, factor_a, j)
            z = multiply_sparse(z, factor_z, j)
        small_weight = prod(p for p in SMALL if b % p)
        total += small_weight * short * (a[j] - z[j])
    return F(total, DENOM * 4 ** (i+j))


squarefree = conditional_product(4, 102, ())
dilation_two = conditional_product(2, 51, (2,)) / 2
gamma = squarefree + dilation_two
result = {
    "scope": "one predeclared Gram entry, no coefficient-range scan",
    "degree": TOTAL,
    "pair": list(PAIR),
    "all_primes": list(PRIMES),
    "small_core_primes": list(SMALL),
    "small_core_count": len(CORES),
    "large_prime_factorization_condition": "Any two primes outside the core have product>106.",
    "probability_integer_denominator": str(DENOM),
    "squarefree_gram_entry": str(squarefree),
    "dilation_two_gram_contribution": str(dilation_two),
    "actual_full_power_gram_entry": str(gamma),
    "actual_entry_sign": (gamma > 0) - (gamma < 0),
    "prime_powers_explanation": "Only a|gcd(4,102)={1,2} contributes to this entry; all 27 cutoff primes retained.",
    "complete_e106_computed": False,
    "author_code_imported": False,
    "lean_claim": False
}
destination = Path(__file__).with_name("HALF_POWER_STRESS_RESULT.json")
destination.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
