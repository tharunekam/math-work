#!/usr/bin/env python3
"""Exact coefficients for Delanoy's MO 121687 polynomial.

levels is the number of original x variables at each equal prefix-sum level.
Every level has positive multiplicity, their sum is n, and the first active y
is y_0.  m lists exponents of the active y variables and sums to 2*n*(n-1).

Return coefficients of the two integer polynomials before normalization:
L = (sum_i x_i**n)**(2*n-2)
R = product_i (x_i**(2*n-2) + product_{j != i} x_j**2).
The desired coefficient sign is the sign of 2**n*L - n**(2*n-2)*R.

All calculations use Python integers.  No floating-point values are used in
coefficient evaluation or witness certification.
"""

from functools import lru_cache
from math import comb


@lru_cache(maxsize=200000)
def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def chain_coefficient(exponents, m):
    """Coefficient in product_j (y_0+...+y_j)**exponents[j]."""
    if len(exponents) != len(m) or sum(exponents) != sum(m):
        return 0
    e_tail = m_tail = 0
    out = 1
    for e, a in zip(reversed(exponents), reversed(m)):
        e_tail += e
        out *= choose(e_tail - m_tail, a)
        if not out:
            return 0
        m_tail += a
    return out


def lhs_coefficient(levels, m):
    n = sum(levels)
    k = 2*n-2
    # dp[u] is the contribution after assigning u of the k summands to the
    # already processed (higher) levels and extracting their y exponents.
    dp = {0: 1}
    m_tail = 0
    for size, a in zip(reversed(levels[1:]), reversed(m[1:])):
        powers = [size**c for c in range(k+1)]
        ndp = {}
        for used, value in dp.items():
            for c in range(k-used+1):
                u = used+c
                b = choose(n*u-m_tail, a)
                if b:
                    ndp[u] = ndp.get(u, 0) + value*choose(k-used, c)*powers[c]*b
        dp = ndp
        m_tail += a
    return sum(v * levels[0]**(k-u) for u, v in dp.items())


def rhs_size_coefficient(levels, m, subset_size):
    """Sum over all proper subsets S of the given size, grouped by levels."""
    n = sum(levels)
    b = 2*(n-1-subset_size)
    dp = {0: 1}
    t_tail = m_tail = 0
    remaining_capacity = n
    for size, a in zip(reversed(levels[1:]), reversed(m[1:])):
        t_tail += size
        remaining_capacity -= size
        ndp = {}
        for used, value in dp.items():
            low = max(0, subset_size-used-remaining_capacity)
            high = min(size, subset_size-used)
            for c in range(low, high+1):
                u = used+c
                factor = choose(b*t_tail+2*n*u-m_tail, a)
                if factor:
                    ndp[u] = ndp.get(u, 0) + value*choose(size, c)*factor
        dp = ndp
        m_tail += a
    return sum(v * choose(levels[0], subset_size-u) for u, v in dp.items())


def rhs_coefficient(levels, m):
    n = sum(levels)
    # The all-first-summand subset duplicates the empty-subset monomial.
    return sum(rhs_size_coefficient(levels, m, s) for s in range(n)) + \
        chain_coefficient([2*(n-1)*t for t in levels], m)


def evaluate(levels, m):
    levels, m = tuple(levels), tuple(m)
    n = sum(levels)
    if n < 3 or not levels or min(levels) <= 0 or len(levels) != len(m):
        raise ValueError("Positive block sizes, n>=3, and equal vector lengths required")
    if min(m) < 0 or sum(m) != 2*n*(n-1):
        raise ValueError("Exponent profile has incorrect homogeneous degree")
    left = lhs_coefficient(levels, m)
    right = rhs_coefficient(levels, m)
    difference = (1 << n)*left - n**(2*n-2)*right
    return {"n": n, "levels": levels, "exponents": m,
            "lhs_integer_coefficient": left,
            "rhs_integer_coefficient": right,
            "scaled_difference": difference,
            "sign": (difference > 0)-(difference < 0)}


if __name__ == "__main__":
    import argparse, json
    parser = argparse.ArgumentParser()
    parser.add_argument("--levels", required=True)
    parser.add_argument("--exponents", required=True)
    args = parser.parse_args()
    result = evaluate(tuple(map(int,args.levels.split(","))),
                      tuple(map(int,args.exponents.split(","))))
    print(json.dumps(result, indent=2))
