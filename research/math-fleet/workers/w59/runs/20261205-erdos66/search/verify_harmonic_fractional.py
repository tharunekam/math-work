"""Verify rational harmonic square roots and both calibrated roundings exactly."""
import argparse
from fractions import Fraction as F
from math import isqrt


def harmonic_root(last):
    q, p, harmonic = [F(0)], [F(1)], [F(1)]
    for n in range(1, last + 1):
        row = sum((q[i] * q[n - i] for i in range(1, n)), F(0))
        q.append((F(1, n * (n + 1)) + row) / 2)
        p.append(p[-1] - q[-1])
        harmonic.append(harmonic[-1] + F(1, n + 1))
    return p, harmonic


def log_two_interval(terms=18):
    # Bound the remaining denominators by the first omitted denominator.
    lo = sum((F(2, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(terms)), F(0))
    tail_bound = F(9, 4 * (2 * terms + 1) * 3 ** (2 * terms + 1))
    return lo, lo + tail_bound


def rounded(value, denominator, log_two):
    def floor_at(log_bound):
        square = (2 / log_bound) * (denominator * value) ** 2
        return min(denominator, isqrt(square.numerator // square.denominator))

    lower, upper = map(floor_at, reversed(log_two))
    if lower != upper:
        raise ArithmeticError("increase the logarithm precision to decide this floor")
    return F(lower, denominator)


def convolution(values, n):
    return sum((values[i] * values[n - i] for i in range(n + 1)), F(0))


def check(last):
    p, harmonic = harmonic_root(last)
    log_two = log_two_interval()
    quadratic = [rounded(x, 16 * (j + 1) * (j + 2), log_two) for j, x in enumerate(p)]
    root = [rounded(x, 32 * (1 + isqrt(j)), log_two) for j, x in enumerate(p)]
    if not all(0 <= x <= y for x, y in zip(p[1:], p)):
        raise ValueError("harmonic root is not a decreasing probability vector")
    for n in range(last + 1):
        if convolution(p, n) != harmonic[n]:
            raise ValueError(f"exact square differs at {n}")
        if n >= 64:
            k = (n + 1).bit_length() - 1
            radius = 2 * (1 + isqrt(k - 1))
            for vector in (quadratic, root):
                if not 2 * k - radius <= convolution(vector, n) <= 2 * k + radius:
                    raise ValueError(f"fractional dyadic envelope fails at {n}")
    return {"last_row": last, "exact_harmonic_rows": last + 1,
            "rational_rows_per_denominator_scheme": max(0, last - 63),
            "initial_p": [str(x) for x in p[:4]]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=int, default=128)
    args = parser.parse_args()
    if args.last < 0:
        parser.error("--last must be nonnegative")
    print(check(args.last))
