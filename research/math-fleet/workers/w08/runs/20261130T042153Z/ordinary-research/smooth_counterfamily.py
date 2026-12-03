"""Construct and audit the quantified width-three smooth counterfamily.

The proof is in SMOOTH_COUNTERFAMILY.md.  Large examples use exact integer
factor-block identities and two independent valuation calculations.  No giant
binomial coefficient is materialized, no factorization assumption is made,
and no successful Erdos 396 endpoint is claimed.
"""

from itertools import combinations
from math import comb, gcd, isqrt
from pathlib import Path
import hashlib
import json


def is_prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def primes_up_to(n):
    return [p for p in range(2, n + 1) if is_prime(p)]


def valuation(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def factorial_valuation(n, p):
    result = 0
    while n:
        n //= p
        result += n
    return result


def binomial_valuation(n, p):
    return factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)


def digit_carries(n, p):
    incoming = 0
    count = 0
    while n:
        n, digit = divmod(n, p)
        incoming = int(2 * digit + incoming >= p)
        count += incoming
    return count


def crt(congruences):
    residue, modulus = 0, 1
    for target, period in congruences:
        assert gcd(modulus, period) == 1
        step = ((target - residue) * pow(modulus, -1, period)) % period
        residue += modulus * step
        modulus *= period
        assert 0 <= residue < modulus
    return residue, modulus


def construct(selected, rogue, deficit, threshold=0):
    selected = sorted(set(selected))
    assert all(is_prime(p) for p in selected)
    assert is_prime(rogue) and rogue >= 11 and rogue not in selected
    assert deficit >= 1 and threshold >= 0

    targets = [(1, 2), (1, 9), (76, 125)]
    targets.extend((1, p) for p in selected if p >= 7)
    b, modulus = crt(targets)
    assert gcd(b, modulus) == 1 and gcd(rogue, modulus) == 1

    period = rogue ** deficit * modulus
    r, u = 0, 1
    while u <= max(threshold, 40 * period):
        r += 1
        u *= rogue
    assert r > deficit

    v0, v_period = crt([
        (1, rogue ** deficit),
        ((b * pow(u, -1, modulus)) % modulus, modulus),
    ])
    assert v_period == period
    low = 5 * u // 8
    v = low + 1 + ((v0 - low - 1) % period)
    assert 8 * v > 5 * u and 10 * v < 7 * u
    assert v % 2 == 1 and v % (rogue ** deficit) == 1
    assert (u * v - b) % modulus == 0 and gcd(u, v) == 1

    x = u * v
    n = 4 * x ** 4 + 1
    q = 4 * v ** 4
    e = 4 * r
    assert n > threshold and n >= 3 and x >= 4
    assert n == rogue ** e * q + 1
    assert q < rogue ** e and q % (rogue ** deficit) == 4
    assert rogue ** (8 * r) < 2 * n and n < rogue ** (8 * r)

    blocks = [
        2 * x * x - 2 * x + 1,
        2 * x * x + 2 * x + 1,
        4,
        u ** 4,
        v ** 4,
        2 * x * x - 1,
        2 * x * x + 1,
    ]
    assert blocks[0] * blocks[1] == n
    assert blocks[2] * blocks[3] * blocks[4] == n - 1
    assert blocks[5] * blocks[6] == n - 2
    assert all(gcd(a, b) == 1 for a, b in combinations(blocks, 2))
    assert all(block * block < 2 * n for block in blocks)
    assert 2 * n - blocks[1] ** 2 == (
        (x - 3) * (4 * x ** 3 + 4 * x * x + 4 * x + 8) + 25
    )

    payments = []
    for p in sorted(set(selected) | {2, 3, 5, rogue}):
        cost = sum(valuation(n - j, p) for j in range(3))
        paid = binomial_valuation(n, p)
        assert paid == digit_carries(n, p)
        if p != rogue:
            assert cost <= paid
        payments.append({
            "prime": p,
            "window_valuation": cost,
            "binomial_valuation": paid,
            "selected": p in selected,
        })

    cost = sum(valuation(n - j, rogue) for j in range(3))
    paid = binomial_valuation(n, rogue)
    assert paid == binomial_valuation(q, rogue) == digit_carries(q, rogue)
    assert cost == e and paid <= e - deficit

    # When no external height threshold dominates, check the explicit upper bound.
    bound = max(threshold, 40 * period)
    assert u <= rogue * bound
    assert n < (rogue * bound) ** 8

    return {
        "selected_primes": selected,
        "rogue_prime": rogue,
        "requested_deficit": deficit,
        "threshold": threshold,
        "M": modulus, "b": b, "crt_period": period,
        "r": r, "u": u, "v": v, "x": x, "n": n,
        "height_decimal_digits": len(str(n)),
        "quotient": q,
        "rogue_exponent": e,
        "rogue_binomial_valuation": paid,
        "actual_deficit": cost - paid,
        "prime_power_certificate": {
            "blocks": blocks,
            "all_21_pairwise_gcds_one": True,
            "all_block_squares_less_than_2n": True,
            "conclusion": "Every entire prime power in n(n-1)(n-2) has square < 2n.",
        },
        "payments": payments,
    }


def small_arithmetic_audit():
    # Independent small checks of valuations and the new polynomial certificate.
    valuation_cases = 0
    for p in (2, 3, 5, 7, 11, 13):
        for n in range(81):
            direct = valuation(comb(2 * n, n), p)
            assert direct == binomial_valuation(n, p) == digit_carries(n, p)
            valuation_cases += 1
    block_cases = 0
    for x in range(3, 100, 2):
        n = 4 * x ** 4 + 1
        a, b = 2 * x * x - 2 * x + 1, 2 * x * x + 2 * x + 1
        c, d = 2 * x * x - 1, 2 * x * x + 1
        assert a * b == n and c * d == n - 2
        assert gcd(a, b) == gcd(c, d) == 1
        assert b * b < 2 * n and d * d < 2 * n
        block_cases += 1

    # A compact concrete width-three prototype, independently fully factored.
    x = 15
    n = 4 * x ** 4 + 1
    factors = {
        n: {13: 1, 37: 1, 421: 1},
        n - 1: {2: 2, 3: 4, 5: 4},
        n - 2: {11: 1, 41: 1, 449: 1},
    }
    for m, fact in factors.items():
        product = 1
        for p, e in fact.items():
            assert is_prime(p)
            product *= p ** e
            assert (p ** e) ** 2 < 2 * n
        assert product == m
    assert valuation(n, 421) == 1 and binomial_valuation(n, 421) == 0
    return {
        "direct_binomial_cases": valuation_cases,
        "polynomial_factor_cases": block_cases,
        "small_width_three_example": {
            "n": n, "full_factorizations": factors,
            "unpaid_prime": 421, "window_valuation": 1, "binomial_valuation": 0,
        },
    }


def main():
    examples = [
        construct([], 11, 1),
        construct([2, 3, 5, 7], 11, 1),
        construct([2, 3, 5, 7], 11, 4),
        construct(primes_up_to(19), 23, 3, 10 ** 20),
        construct(primes_up_to(37), 41, 8),
    ]
    source = Path(__file__)
    result = {
        "status": "all_exact_integer_checks_passed",
        "lean_compiled": False,
        "script_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "small_arithmetic_audit": small_arithmetic_audit(),
        "examples": examples,
        "scope": "Failed width-three endpoints with complete prime-power size certificates; no successful endpoint or catalog closure.",
    }
    target = source.with_name("smooth_counterfamily_audit.json")
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "small_audit": result["small_arithmetic_audit"],
        "examples": [
            {k: case[k] for k in (
                "selected_primes", "rogue_prime", "requested_deficit", "r",
                "height_decimal_digits", "rogue_exponent", "rogue_binomial_valuation",
                "actual_deficit",
            )}
            for case in examples
        ],
        "output": str(target),
    }, indent=2))


if __name__ == "__main__":
    main()
