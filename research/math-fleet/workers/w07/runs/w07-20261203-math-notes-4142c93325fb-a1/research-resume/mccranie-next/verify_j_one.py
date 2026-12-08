"""Exact certificate for the j=1 exclusion, using the Python standard library."""

from fractions import Fraction
from itertools import zip_longest
from math import comb


# Polynomials are tuples of coefficients in increasing order of degree.
def normalize(coefficients):
    coefficients = list(coefficients)
    while coefficients and not coefficients[-1]:
        coefficients.pop()
    return tuple(coefficients)


def add(*polynomials):
    return normalize(map(sum, zip_longest(*polynomials, fillvalue=0)))


def scale(scalar, polynomial):
    return normalize(scalar * c for c in polynomial)


def subtract(left, right):
    return add(left, scale(-1, right))


def multiply(left, right):
    if not left or not right:
        return ()
    product = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i + j] += a * b
    return normalize(product)


def compose(outer, inner):
    result = ()
    for coefficient in reversed(outer):
        result = add(multiply(result, inner), (coefficient,))
    return result


def evaluate(polynomial, value):
    result = 0
    for coefficient in reversed(polynomial):
        result = result * value + coefficient
    return result


def shifted_coefficients(polynomial, base):
    # Coefficients of polynomial(base+x) by the binomial theorem.
    return tuple(sum(polynomial[i] * comb(i, j) * base ** (i - j)
                     for i in range(j, len(polynomial)))
                 for j in range(len(polynomial)))


def remainder(dividend, divisor):
    while len(dividend) >= len(divisor):
        shift = len(dividend) - len(divisor)
        coefficient = Fraction(dividend[-1], divisor[-1])
        dividend = subtract(dividend, (0,) * shift + scale(coefficient, divisor))
    return dividend


def resultant(left, right):
    # The Euclidean recursion for the signed resultant over Q.
    if not right:
        return Fraction(0)
    m, n = len(left) - 1, len(right) - 1
    if n == 0:
        return Fraction(right[0]) ** m
    if m < n:
        return (-1) ** (m * n) * resultant(right, left)
    residue = remainder(left, right)
    if not residue:
        return Fraction(0)
    r = len(residue) - 1
    return ((-1) ** (m * n) * Fraction(right[-1]) ** (m - r)
            * resultant(right, residue))


H = (9, 63, 216, 477, 752, 891, 818, 585, 325, 138, 43, 9, 1)
EXPECTED = {
    ("A", 2): (1239397, 15, 7),
    ("A", 4): (84516507361537, 33, 16),
    ("B", 1): (1349563, 15, 8),
    ("B", 3): (12620031313250356228, 27, 14),
    ("B", 5): (3446843007192267457902813003569259427943, 75, 38),
}


def verify_H():
    # Both sides are polynomials of degree at most 12 in d. If K has
    # numerator -(d+1)^2 and denominator d, the numerator of V has
    # degree at most 5 over denominator d^2.
    for d in range(1, 14):
        K = Fraction(-(d + 1) ** 2, d)
        V = (K + 1) * ((K + 2) * d + 3 * K + 1) - d
        assert evaluate(H, d) == -d**5 * ((K + 1) * V**2 - K + 1)


def verify_chain(family):
    start = 3 if family == "A" else 1
    h = (0, 1)
    d = h if family == "A" else (2, 2, 1)
    one_more_d = add(d, (1,))
    k = multiply(one_more_d, h)
    if family == "B":
        k = add(k, (1,))
    extended_H = compose(H, d)
    checked = 0
    for stage in range(1, 7):
        D = add(multiply(d, k), multiply(one_more_d, one_more_d))
        assert D[-1] == 1
        assert min(shifted_coefficients(D, start)) > 0
        if stage == 6:
            difference = subtract(D, extended_H)
            assert min(shifted_coefficients(difference, start)) == 1
            break
        if evaluate(k, 1) % 2 == 1:
            R = remainder(extended_H, D)
            assert all(coefficient.denominator == 1 for coefficient in R)
            bound = abs(resultant(D, R))
            assert bound.denominator == 1 and bound > 0
            t = start
            count = 0
            while evaluate(D, t) <= bound:
                assert evaluate(extended_H, t) % evaluate(D, t) != 0
                count += 1
                t += 2
            assert (bound, t - 2, count) == EXPECTED[family, stage]
            checked += count
            print(f"{family}{stage}: resultant {bound}, last odd t {t - 2}, "
                  f"{count} excluded.")
        h = subtract(add(multiply(one_more_d, k), scale(2, d)), h)
        k = subtract(subtract(multiply(one_more_d, h), (1,)), k)
    return checked


def verify_fixed_j_witnesses():
    # This polynomial difference has degree at most two in each variable.
    # It ensures that p and r are individually real at every real t.
    for k in range(3):
        for d in range(3):
            for j in range(3):
                for h in range(3):
                    B = (k + 2) * d + k + j - 1
                    p = k + 1 + h
                    r = k + 1 + B - h
                    F = h * h - B * h + k * (k + 1) - d
                    V = (k + 1) * ((k + 2) * d + 3 * k + j) - d
                    assert p * r + F == V
    # Exceptional j=11 family, initial h=1 and k=d+3.
    for stage, prime, d, expected in [(2, 3, 1, 1), (4, 7, 3, 2), (6, 3, 1, 1)]:
        h, k = 1, d + 3
        for _ in range(stage - 1):
            h = (d + 1) * k + 2 * d + 10 - h
            k = (d + 1) * h - 1 - k
        D = (11 * (d + 3) - 3) * k + (d + 11)**2
        V = (k + 1) * ((k + 2) * d + 3 * k + 11) - d
        P = (k + 1) * V**2 - k + 1
        assert D % prime == 0 and P % prime == expected
    print("Explicit real-factor identity and all j=11 witnesses verified.")


if __name__ == "__main__":
    verify_H()
    count = verify_chain("A") + verify_chain("B")
    assert count == 83
    print("The two unbounded chains reduce to 83 exact divisibility failures.")
    verify_fixed_j_witnesses()
