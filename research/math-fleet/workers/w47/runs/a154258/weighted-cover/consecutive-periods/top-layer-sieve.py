"""Check the elementary integer lower bound for a top prime layer.

A rejected period cannot be the exact joint period of an inclusion-minimal
full cover. This sieve is independent of the finite-shift census.
"""
from argparse import ArgumentParser
import json


def factorization(n):
    p = 2
    while p * p <= n:
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if exponent:
            yield p, exponent
        p = 3 if p == 2 else p + 2
    if n > 1:
        yield n, 1


def least_contributors(q):
    lo, hi = 0, 1
    while 8000 * hi**3 < q**4:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if 8000 * mid**3 >= q**4:
            hi = mid
        else:
            lo = mid
    harmonic_grid = (q * q + (4*q + 8)//3 - 1) // ((4*q + 8)//3)
    return max(hi, harmonic_grid)


def factorial_binary_lower(n):
    """Sum floor(log_2 j), 1 <= j <= n, including n=0."""
    if n == 0:
        return 0
    width = n.bit_length() - 1
    return width * (n + 1) - (1 << (width + 1)) + 2


def exclusion(d):
    assert d > 0 and d % 2 == 0
    for q, e in factorization(d):
        if q < 7:
            continue
        k = least_contributors(q)
        power = q**e
        binary = (k * (power.bit_length() - 1)
                  + factorial_binary_lower(k // 2)
                  + factorial_binary_lower((k + 1) // 2))
        # The product is at least 2^binary. The state gcd ratio is bounded
        # above by 2 phi^2 * phi^(D(1-1/q)/2). Use 2 phi^2 < 8 and
        # phi^10 < 2^7, so the comparison uses only integers.
        if 20*q*(binary - 3) >= 7*d*(q-1):
            return {"prime": q, "exponent": e, "top_characteristics": k,
                    "product_lower_binary_exponent": binary}
    return None


if __name__ == "__main__":
    args = ArgumentParser()
    args.add_argument("limit", type=int)
    options = args.parse_args()
    print(json.dumps({"through": options.limit, "excluded": [
        [d, row] for d in range(2, options.limit + 1, 2)
        if (row := exclusion(d)) is not None]}))
