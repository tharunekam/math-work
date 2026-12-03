"""Find and exactly audit a paid local prime beyond the uniform size filter.

This is a local counterexample under exact R4 alignment. It does not assert
that the entire width-19 window divides the central binomial coefficient.
No large binomial coefficient is expanded.
"""

from __future__ import annotations

import json
from math import factorial
from pathlib import Path


def valuation(n: int, p: int) -> int:
    assert n > 0
    ans = 0
    while n % p == 0:
        ans += 1
        n //= p
    return ans


def central_valuation(n: int, p: int) -> int:
    ans = 0
    power = p
    while power <= 2 * n:
        ans += (2 * n) // power - 2 * (n // power)
        power *= p
    return ans


def digits(n: int, p: int) -> list[int]:
    ans = []
    while n:
        n, digit = divmod(n, p)
        ans.append(digit)
    return ans[::-1] or [0]


def carries(n: int, p: int) -> int:
    carry = 0
    ans = 0
    while n or carry:
        n, digit = divmod(n, p)
        carry = int(2 * digit + carry >= p)
        ans += carry
    return ans


def find_example() -> dict:
    width, mersenne_depth, p, offset = 19, 12, 23, 12
    small_primes = [2, 3, 5, 7, 11, 13, 17, 19]
    modulus = factorial(width) // 2 ** (mersenne_depth - 1) * (11 * 13 * 17 * 19)
    assert modulus == 2_743_489_034_562_276_000
    assert factorial(width) % (2**mersenne_depth - 1) == 0
    assert width < 2 ** (valuation(factorial(width), 2) - (mersenne_depth - 1))
    tested = 0
    result = None
    for digit_count in [18, 19]:
        exponent = digit_count + 1
        residue = (-(offset + 1) * pow(pow(p, exponent, modulus), -1, modulus)) % modulus
        lower = 12 * (p**digit_count - 1) // (p - 1)
        upper = p**digit_count - 1
        start = max(0, (lower - residue + modulus - 1) // modulus)
        stop = (upper - residue) // modulus
        for multiplier in range(start, stop + 1):
            q = residue + modulus * multiplier
            work = q
            accepted_digits = 0
            tested += 1
            while work:
                work, digit = divmod(work, p)
                if digit < 12:
                    break
                accepted_digits += 1
            if work or digit < 12 or accepted_digits != digit_count:
                continue
            n = p**exponent * q + offset
            result = (n, q, exponent, digit_count, residue, multiplier)
            break
        if result is not None:
            break
    assert result is not None, "No example in the explicitly bounded search"
    n, q, exponent, digit_count, residue, multiplier = result
    assert n >= width
    assert (n + 1) % modulus == 0
    assert digits(q, p) == [d for d in digits(q, p) if 12 <= d <= 22]
    assert len(digits(q, p)) == exponent - 1
    assert valuation(n - offset, p) == exponent
    assert central_valuation(n, p) == carries(n, p) == exponent
    assert central_valuation(q, p) == carries(q, p) == exponent - 1
    assert p ** (2 * exponent) > 2 * n
    rows = []
    for prime in small_primes + [p]:
        cost = sum(valuation(n - j, prime) for j in range(width))
        payment = central_valuation(n, prime)
        assert payment == carries(n, prime)
        assert cost <= payment
        rows.append({"prime": prime, "window_cost": cost, "binomial_payment": payment})
    return {
        "claim": "Exact R4 alignment and all p<=19 payments, plus exact p=23 payment; the p=23 squared-size filter fails",
        "not_claimed": "Full-window divisibility, other large-prime payments, minimality, Lean compilation",
        "width": width,
        "mersenne_depth": mersenne_depth,
        "modulus": str(modulus),
        "endpoint": str(n),
        "endpoint_plus_one_over_modulus": str((n + 1) // modulus),
        "prime": p,
        "offset": offset,
        "exact_offset_valuation": exponent,
        "quotient": str(q),
        "quotient_digits_msd_first": digits(q, p),
        "endpoint_digits_msd_first": digits(n, p),
        "quotient_carries": carries(q, p),
        "endpoint_carries": carries(n, p),
        "twice_endpoint": str(2 * n),
        "squared_prime_power": str(p ** (2 * exponent)),
        "local_payments": rows,
        "quotient_residue_mod_modulus": str(residue),
        "quotient_multiplier": str(multiplier),
        "tested_quotients": tested,
        "search_digit_counts": [18, 19],
    }


if __name__ == "__main__":
    result = find_example()
    target = Path(__file__).with_suffix(".json")
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in ["endpoint", "prime", "offset", "exact_offset_valuation", "quotient", "tested_quotients"]}, indent=2))
