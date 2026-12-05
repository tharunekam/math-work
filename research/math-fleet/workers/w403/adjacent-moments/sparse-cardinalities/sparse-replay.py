"""Independent binary-by-binary replay with memoized moment insertion."""
import json
import sys
from functools import lru_cache
from math import isqrt, prod


@lru_cache(maxsize=65000)
def row(indices, d):
    if not indices:
        return 1
    return row(indices[:-1], d) + (d << indices[-1]) * row(indices[:-1], d + 1)


@lru_cache(maxsize=20000)
def base(indices, q):
    n = len(indices)
    return row(indices, q - n + 1), prod(range(q - n + 1, q + 1)) << sum(indices)


def interval(indices, q, e, minimum):
    num, den = base(indices, q)
    # Derivative at a further reciprocal is at most
    # (1/q)/(1-(2/minimum)/(q-1)).
    mul = (q * (minimum * (q - 1) - 2)) << e
    return num * mul, num * mul + den * minimum * (q - 1), den * mul


def check(j, isOrd, R):
    K = 1 << (2 * j + 1)
    p = isqrt(K) - 1
    P = (p + 1) * (p + 2)
    s, t = (p, p) if isOrd else (p + 2, p - 2)
    counts = [0, R]

    def next_bit(S, T, e):
        counts[0] += 1
        counts[1] = max(counts[1], e)
        lo, hi, den = interval(S if isOrd else T, p, e, 1 << R)
        lo2, hi2, den2 = interval(T if isOrd else S, p + 2, e, 1 << R)
        if K * lo * den2 > P * hi2 * den or P * lo2 * den > K * hi * den2:
            return
        diff = row(S, 1) - row(T, 3)
        if not diff:
            raise AssertionError(('equal prefix', j, isOrd, R, S, T))
        assert diff % (2 << e) == 0
        pos = e + 1
        # At this one exponent the two insertion coefficients are both odd.
        for tbit in (0, 1):
            sbit = tbit ^ ((diff >> pos) & 1)
            if len(S) + sbit <= s and len(T) + tbit <= t:
                next_bit(S + (pos,) * sbit, T + (pos,) * tbit, pos)

    next_bit((R,), (R,), R)
    return [j, isOrd, R, *counts]


def run(limit):
    results = []
    for j in range(1, limit + 1):
        k = 1 << (2 * j + 1)
        p = isqrt(k) - 1
        if p < 5 or p % 2 == 0:
            continue
        n = (p + 1) * (p + 2)
        for is_ord in (True, False):
            s = p if is_ord else p + 2
            if s % 3 == 1:
                continue
            v = 1
            while abs(k - n) * p * (1 << v) < 2 * max(k, n):
                results.append(check(j, is_ord, v))
                v += 1
    return results


if __name__ == '__main__':
    print(json.dumps(run(int(sys.argv[1]) if len(sys.argv) > 1 else 100)))
