"""Compute exact derivative-one obstruction periods over binary fields."""

import argparse
import json
from math import gcd, lcm


def polynomial_remainder(dividend, divisor):
    while dividend.bit_length() >= divisor.bit_length():
        dividend ^= divisor << (dividend.bit_length() - divisor.bit_length())
    return dividend


def polynomial_gcd(left, right):
    while right:
        left, right = right, polynomial_remainder(left, right)
    return left


def divide_exact(dividend, divisor):
    quotient = 0
    while dividend.bit_length() >= divisor.bit_length():
        shift = dividend.bit_length() - divisor.bit_length()
        quotient ^= 1 << shift
        dividend ^= divisor << shift
    assert dividend == 0
    return quotient


def square_mod(poly, modulus):
    squared = 0
    while poly:
        term = poly & -poly
        squared |= 1 << (2 * (term.bit_length() - 1))
        poly ^= term
    return polynomial_remainder(squared, modulus)


def derivative_one(d):
    # Each set bit j in d contributes (1 + X^(2^j)).
    product = 1
    bits = d
    while bits:
        term = bits & -bits
        product ^= product << term
        bits ^= term
    return product ^ 1 ^ (1 << d)


def remove_four_roots(d):
    poly = derivative_one(d)
    residual = divide_exact(poly, 0b110)
    multiplicity = 0
    while polynomial_remainder(residual, 0b111) == 0:
        residual = divide_exact(residual, 0b111)
        multiplicity += 1
    q = (d-1) & -(d-1)
    expected = 1 if d % 3 == 2 else q + (q % 3 == 1)
    assert multiplicity == expected
    assert polynomial_gcd(residual, 0b10010) == 1
    assert (residual == 1) == (d in {5, 7, 13})
    return residual, multiplicity


def least_obstruction(d, residual):
    # An irreducible factor of degree r splits in GF(2^m) iff r divides m.
    # If any unit-compatible even degree works, one of the degrees
    # lcm(2,r) already works, with r <= deg(residual).
    max_degree = 2 * (residual.bit_length() - 1)
    frobenius = 2
    for n in range(1, max_degree + 1):
        frobenius = square_mod(frobenius, residual)
        if n % 2 or gcd(d, (1 << n) - 1) != 1:
            continue
        factor = polynomial_gcd(residual, frobenius ^ 2)
        if factor != 1:
            # n is minimal; the degree counts all additional derivative-one roots.
            return n, 4 + (factor.bit_length() - 1)
    return None


def census(limit):
    records = {}
    for d in range(5, limit + 1, 2):
        if d % 3 == 0:
            continue
        residual, multiplicity = remove_four_roots(d)
        obstruction = least_obstruction(d, residual) if residual != 1 else None
        records[d] = dict(
            multiplicity=multiplicity, residual_degree=residual.bit_length() - 1,
            first_even_unit_degree=obstruction[0] if obstruction else None,
            fiber_size=obstruction[1] if obstruction else None,
        )
        if obstruction:
            assert obstruction[1] % 6 == 4
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=255)
    args = parser.parse_args()
    print(json.dumps(census(args.limit), indent=2))
