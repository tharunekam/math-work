"""Check cyclic signed witnesses, exact alternating lower bounds, and counts."""

from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import comb


def signed_witness(value):
    width = value.bit_length()
    unit = 1 << width
    ones = value.bit_count()
    zeros = width - ones
    if zeros == 0:
        # The one interval covers the entire word when the positive region is empty.
        return unit, 1
    bits = [(value >> i) & 1 for i in range(width)]
    loads = [sum(bits[(i + j) % width] for j in range(zeros)) for i in range(width)]
    start = loads.index(min(loads))
    selected = {(start + j) % width for j in range(zeros)}
    pos = 0
    neg = 0
    intervals = 0
    for i in range(width):
        if i in selected:
            pos += bits[i] << i
        else:
            neg += (1 - bits[i]) << i
            if i == 0 or i - 1 in selected:
                neg += 1 << i
                intervals += 1
            if i == width - 1 or i + 1 in selected:
                pos += 1 << (i + 1)
    k = min(loads)
    assert k * width <= ones * zeros
    assert pos.bit_count() <= k + intervals and neg.bit_count() <= k + intervals
    return pos, neg


@lru_cache(None)
def weight(n):
    if n <= 1:
        return n
    if n % 2 == 0:
        return weight(n // 2)
    return 1 + min(weight(n // 2), weight(n // 2 + 1))


def na_form(n):
    digits = []
    while n:
        digit = 0 if n % 2 == 0 else (1 if n == 1 or n % 4 == 1 else -1)
        digits.append(digit)
        n = (n - digit) // 2
    return digits


def check():
    max_width = 15
    for v in range(1, 1 << max_width):
        s = v.bit_length()
        U = 1 << s
        p, n = signed_witness(v)
        assert p - n == v
        assert p * 2 < 3 * U and n < U
        assert max(p.bit_count(), n.bit_count()) <= v.bit_count() * (s - v.bit_count()) // s + 2
        assert 2 * (U + v - n) > U
        if p >= U:
            assert 2 * (p - U) < U
        ds = na_form(v)
        assert sum(d * (1 << i) for i, d in enumerate(ds)) == v
        assert all(not (d and e) for d, e in zip(ds, ds[1:]))
        assert sum(bool(d) for d in ds) == weight(v) and len(ds) <= s + 1
    print(f'Cyclic witnesses / ray room / NAF checked at every 1 <= v < 2^{max_width}.')

    for m in range(1, 201):
        u = (4**m - 1) // 3
        assert weight(u) == weight(u + 1) == m
        assert weight(u // 2) < weight(u // 2 + 1)
        c = (m + 2) // 2
        P = (1 << (2 * c - 1)) + sum(1 << (2 * i) for i in range(c, m))
        N = 1 + sum(1 << (2 * i + 1) for i in range(c - 1))
        assert P - N == u
        assert max(P.bit_count(), N.bit_count()) == m // 2 + 1
    print('Alternating radius identities checked for m=1..200.')

    for L in range(1, 20):
        words = Counter()
        for j in range((L + 1) // 2 + 1):
            words[j] = (1 << j) * comb(L - j + 1, j)
        f = sum(Fraction(count, 1 << j) for j, count in words.items())
        assert f <= 2 * Fraction(13, 8)**L
    assert 13**32 * 2**7 < 16**32
    print('Exact weighted-word checks and exponential decay inequality passed.')


if __name__ == '__main__':
    check()
