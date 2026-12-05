"""Exact finite certificate for the sharp ratio gap below one tenth."""
from fractions import Fraction
from itertools import product

R = Fraction(137269, 1373010)
P, Q = R.numerator, R.denominator
DIGITS = range(10)


def adjacent(m):
    digits = list(map(int, str(m)))
    return int("0" + "".join(str(abs(a - b)) for a, b in zip(digits, digits[1:])))


def weight(b):
    return max(11 * Q * (b + 1) - 10 * P, 11 * Q * (10 - b) - 100 * P)


def potential(m):
    return 110 * (Q * adjacent(m) - P * m) + weight(m % 10)


def main():
    for b, a in product(DIGITS, repeat=2):
        assert weight(b) > 0
        assert 110 * (Q * abs(b - a) - P * a) + weight(a) <= 10 * weight(b)
    chains = []
    for a in range(1, 10):
        n, d = 0, a
        while d < 10:
            n = 10 * n + d
            chains.append(n)
            d *= 2
    exits = []
    for c in chains:
        assert Q * adjacent(c) < P * c
        for a in DIGITS:
            m = 10 * c + a
            if adjacent(m) < m // 10:
                exits.append(m)
    assert all(potential(m) <= 0 for m in exits)
    equal = sorted(m for m in exits if potential(m) == 0)
    assert equal == [12481]
    assert (1247 + Fraction(9, 10)) / (12481 + Fraction(10, 11)) == R
    print("certified all 100 transitions,", len(chains), "doubling chains,", len(exits), "first negative exits")
    print("zero-potential exit:", equal)
    print("sharp below-one-tenth supremum:", R)
    print("gap width:", Fraction(1, 10) - R)


if __name__ == "__main__":
    main()
