"""Compare the census to factorization and Frobenius conjugacy in residue fields."""

import csv
import json
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path

from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_factor


def reduce_polynomial(f, modulus):
    for i in range(f.bit_length() - modulus.bit_length(), -1, -1):
        if (f >> (i + modulus.bit_length() - 1)) & 1:
            f ^= modulus << i
    return f


def field_product(a, b, modulus):
    full = 0
    while b:
        term = b & -b
        full ^= a << (term.bit_length() - 1)
        b ^= term
    return reduce_polynomial(full, modulus)


@cache
def folded(n):
    return sum((comb(n-1-i, i) % 2) << i for i in range((n-1)//2 + 1))


def derivative(f):
    degrees = [i for i in range(f.bit_length()) if i % 2 and f & (1 << i)]
    return sum(1 << (i-1) for i in degrees)


@cache
def nonzero_critical_factors(critical):
    assert critical
    while not (critical & 1):
        critical >>= 1
    if critical == 1:
        return ()
    coefficients = [ZZ((critical >> i) & 1) for i in range(critical.bit_length()-1, -1, -1)]
    _, factors = gf_factor(coefficients, 2, ZZ)
    return tuple(sum(int(c) << j for j, c in enumerate(reversed(p))) for p, _ in factors)


def minimal_polynomial_of_conjugates(x, modulus):
    initial = x
    coefficients = [1]
    while True:
        product = [0] * (len(coefficients)+1)
        for i, c in enumerate(coefficients):
            product[i] ^= field_product(c, x, modulus)
            product[i+1] ^= c
        coefficients = product
        x = field_product(x, x, modulus)
        if x == initial:
            break
    assert all(c in (0, 1) for c in coefficients)
    return sum(c << i for i, c in enumerate(coefficients))


@cache
def branches(f):
    critical = derivative(f)
    assert critical and (critical & 1 or f & 1 == 0)
    values = set()
    for q in nonzero_critical_factors(critical):
        y = reduce_polynomial(f, q)
        if y:
            values.add(minimal_polynomial_of_conjugates(y, q))
    return values


def main():
    near = Path(__file__).resolve().parent
    counts = Counter()
    with (near / "pairs.csv").open() as stream:
        for row in csv.DictReader(stream):
            d, u = int(row["D"]), int(row["u"])
            g = folded(u) << ((d-u)//2)
            s = derivative(g).bit_length()-1
            assert int(row["M"]) == g.bit_length()-1 and int(row["deg_G_prime"]) == s
            overlap = branches(folded(d)) & branches(g)
            assert (not overlap) == (int(row["common_nonzero_branch_polynomial"], 16) == 1)
            verified = 2*s >= (d-1)//2 and not overlap
            assert verified == bool(int(row["certified"]))
            counts["pairs"] += 1
            counts["certified"] += int(verified)
    print(json.dumps(dict(counts), sort_keys=True))


if __name__ == "__main__":
    main()
