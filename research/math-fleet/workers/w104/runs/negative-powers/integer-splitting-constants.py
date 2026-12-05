#!/usr/bin/env python3
"""Compute splitting-constant upper bounds using squarefree unramified fibres."""
import csv
import math
import sys

def degree(f):
    return f.bit_length() - 1

def divide(f, g):
    q = 0
    while degree(f) >= degree(g):
        shift = degree(f) - degree(g)
        q ^= 1 << shift
        f ^= g << shift
    return q, f

def gcd(f, g):
    while g:
        f, g = g, divide(f, g)[1]
    return f

def product(f, g):
    out = 0
    while g:
        if g & 1:
            out ^= f
        g >>= 1
        f <<= 1
    return out

SQUARE_BYTES = [sum(((i >> j) & 1) << (2*j) for j in range(8)).to_bytes(2, "little")
                for i in range(256)]

def square(f):
    values = f.to_bytes((f.bit_length() + 7) // 8, "little")
    return int.from_bytes(b"".join(SQUARE_BYTES[i] for i in values), "little")

def derivative(f):
    return sum(1 << (j-1) for j in range(1, f.bit_length(), 2) if (f >> j) & 1)

def compose(f, g):
    out = 0
    for j in range(degree(f), -1, -1):
        out = product(out, g) ^ ((f >> j) & 1)
    return out

def small_irreducibles(max_degree):
    factors = [2, 3]
    for f in range(5, 1 << (max_degree + 1), 2):
        if all(divide(f, g)[1] for g in factors if 2 * degree(g) <= degree(f)):
            factors.append(f)
    return factors[2:]

def gcd_splitting_degree(polynomial, bound):
    """Return gcd(bound,lcm(factor degrees)), or None at a ramified fibre."""
    if gcd(polynomial, derivative(polynomial)) != 1:
        return None
    frobenius = 2
    factor_degree = 1
    result = 1
    remaining = polynomial
    while 2 * factor_degree <= degree(remaining):
        frobenius = divide(square(frobenius), remaining)[1]
        part = gcd(frobenius ^ 2, remaining)
        if part != 1:
            result = math.lcm(result, math.gcd(factor_degree, bound))
            if result == bound:
                return result
            remaining, rest = divide(remaining, part)
            assert not rest
            if remaining == 1:
                return result
            frobenius = divide(frobenius, remaining)[1]
        factor_degree += 1
    # Any two remaining irreducibles would have total degree >=2*factor_degree.
    return math.lcm(result, math.gcd(degree(remaining), bound))

def multiplicative_order_two(b):
    value = 2 % b
    order = 1
    while value != 1:
        value = 2 * value % b
        order += 1
    return order

def rows():
    candidates = small_irreducibles(8)
    for b in range(9, 256, 2):
        r = b-1
        L = 0
        while r % 2 == 0:
            r //= 2
            L += 1
        if r == 1:
            continue
        start = bound = multiplicative_order_two(b)
        H = sum(1 << j for j in range(b) if j & b == j)
        chosen = []
        for J in candidates:
            if bound <= 2:
                break
            test = gcd_splitting_degree(compose(J, H), bound)
            if test is not None and test < bound:
                bound = test
                chosen.append(str(J))
        yield b, L, r, start, bound, " ".join(chosen)

if __name__ == "__main__":
    result = list(rows())
    assert len(result) == 119
    assert [(b, c) for b, _, _, _, c, _ in result if c > 2] == [
        (13, 4), (57, 6), (205, 4), (241, 8)]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["b", "L", "r", "ord_b", "constant_degree_divides", "specializations"])
    writer.writerows(result)
