"""Verify polynomial identities and finite arithmetic used in the two notes.

Only the Python standard library is required. No range search for
hyperperfect numbers is performed. The polynomial identity checks use exact
interpolation on explicitly bounded-degree differences.
"""

from fractions import Fraction
from math import isqrt


def divisors(number):
    small = [n for n in range(1, isqrt(number) + 1) if number % n == 0]
    return sorted(set(small + [number // n for n in small]))


def check_defect_one():
    rows = {}
    for d in (1, 3, 5, 7):
        R = 3 * d * (d + 2) * (d * d + 4 * d + 6)
        candidates = []
        for L in divisors(R):
            u, rem = divmod(L + d, d + 3)
            if rem or u < 12 or u % 2:
                continue
            P = u**3 - d * u**2 - (d + 1) * u - d
            v, rem = divmod(P, L)
            candidates.append((u, rem, None if rem else u * u - 4 * v))
        rows[d] = candidates
    assert rows == {
        1: [],
        3: [(14, 72, None), (68, 180, None)],
        5: [(40, 0, 892), (670, 0, 225920)],
        7: [],
    }
    assert all(isqrt(n) ** 2 < n for n in (892, 225920))
    print("Defect-one divisor table:", rows)


def check_polynomials():
    # In each of u,v,k the differences below have degree at most 4.
    for u in range(5):
        for v in range(5):
            for k in range(5):
                w = u - 1
                T = v * w + u * u + u + 1
                D = v * v - k * T
                d = (k + 1) * w - v
                A = (k + 2) * d + 3 * k
                j = w - A
                alpha = j * (d + 3) - 3
                beta = d + j
                assert d * T == u * (u * u - 3 * v - 1) - (D - 1) * w
                assert w * (A - w) == d * d - 3 * k - D
                assert D == alpha * k + beta * beta

    # The resulting P has degree five in X. Multiplying by alpha**5
    # makes its value at -beta**2 / alpha an integer. The constant-term
    # argument in the proof certifies oddness for all odd d and j.
    def V(X, d, j):
        return (X + 1) * ((X + 2) * d + 3 * X + j) - d

    def P(X, d, j):
        return (X + 1) * V(X, d, j) ** 2 - X + 1

    assert P(-4, 1, 1) == -4327
    assert divisors(4327) == [1, 4327]
    assert 65**2 < 4327 - 2 < 66**2
    for d, j in [(1, 1), (1, 3), (3, 1), (5, 9)]:
        alpha, beta = j * (d + 3) - 3, d + j
        H = alpha**5 * P(Fraction(-beta**2, alpha), d, j)
        assert H.denominator == 1 and H.numerator % 2
        # Difference of the two numerators is always divisible by D,
        # independently of whether the full Euler equation holds.
        for k in (3, 5, 11, 29):
            D = alpha * k + beta * beta
            assert (alpha**5 * P(k, d, j) - H.numerator) % D == 0
    print("Variable-defect identities and the prime 4327 verified.")


def check_constants():
    assert 5 * 132**2 + 5 < 100000
    assert 729 * 10**20 * 4**46 < 15**46
    assert 3**15 > 2 * Fraction(7, 3) ** 5
    print("Constants in the exponent and absolute bounds verified.")


if __name__ == "__main__":
    check_defect_one()
    check_polynomials()
    check_constants()
