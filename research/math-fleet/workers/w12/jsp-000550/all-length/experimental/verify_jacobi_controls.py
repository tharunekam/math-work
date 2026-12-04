#!/usr/bin/env python3
"""Independently substitute Jacobi symbols of actual cell packets in both systems."""
import hashlib
import json
import math
from pathlib import Path

import jacobi_cells as jc
import verify_jacobi_system as systems


def jacobi(numerator, denominator):
    """Return the Jacobi symbol for a positive odd denominator."""
    sign = 1
    numerator %= denominator
    while numerator:
        while numerator % 2 == 0:
            numerator //= 2
            if denominator % 8 in (3, 5):
                sign = -sign
        if numerator % 4 == denominator % 4 == 3:
            sign = -sign
        numerator, denominator = denominator % numerator, numerator
    return sign if denominator == 1 else 0


def satisfies(rows, vector):
    return all(((row >> 1) & vector).bit_count() % 2 == row % 2 for row in rows)


def main():
    controls = 0
    distinct = []
    for n in range(1500):
        lo = jc.block(n)
        for m in range(n, n + 6):
            if math.lcm(*range(n + 1, n + 6)) != math.lcm(*range(m + 1, m + 6)):
                continue
            hi = jc.block(m)
            left, right = math.prod(lo['s']), math.prod(hi['s'])
            g = math.gcd(left, right)
            packets = [math.gcd(a, b) for a in lo['A'] for b in hi['A']]
            chars = [sum((jacobi(s, w) == -1) << bit for bit, s in enumerate((-1, 2, 3)))
                     for w in packets]
            assert chars == [jc.character(w) for w in packets]
            for i in range(5):
                assert math.prod(packets[i * 5:i * 5 + 5]) == lo['A'][i]
                assert math.prod(packets[i::5]) == hi['A'][i]
            vector = sum(ch << (3 * i) for i, ch in enumerate(chars))
            assert satisfies(jc.system(left // g, right // g, lo, hi), vector)
            vector = 0
            for (e, f), bit in systems.PAIR.items():
                s = jacobi(packets[f], packets[e])
                assert s in (-1, 1)
                vector |= (s == -1) << bit
            assert satisfies(systems.second_system(lo, hi, chars), vector)
            if n != m:
                distinct.append([n, m])
            controls += 1
    sources = [Path(__file__), Path(jc.__file__), Path(systems.__file__)]
    print(json.dumps(dict(source_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                                         for p in sources}, true_equal_lcm_controls=controls,
                          distinct_positive_starts=distinct), indent=2))


if __name__ == '__main__':
    main()
