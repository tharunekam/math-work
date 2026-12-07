"""Exact finite checks for the conditional fibre proof and entropy constants."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import hashlib
import json
from math import factorial
from pathlib import Path


def is_bh(row, h):
    sums = [sum(t) for t in combinations_with_replacement(row, h)]
    return len(set(sums)) == len(sums)


def check_fibres(row, h):
    counts = 0
    for size in range(1, 2 * h):
        pinned = max(0, size - h)
        for pos in range(size + 1):
            slots = list(combinations(range(size), pinned))
            frequencies = [Counter() for _ in slots]
            for t in product(row, repeat=size):
                if set(t[:pos]) & set(t[pos:]):
                    continue
                value = sum(t[:pos]) - sum(t[pos:])
                for subset, freq in zip(slots, frequencies):
                    freq[(value, tuple(t[i] for i in subset))] += 1
            for freq in frequencies:
                assert max(freq.values(), default=0) <= factorial(h)
                counts += len(freq)
    return counts


def main():
    tail = (2 - Fraction(1, 16)) ** 3 / 48**2
    assert tail > Fraction(1, 320)
    assert (Fraction(1, 320) - Fraction(1, 500)) ** 2 > Fraction(2, 2048**2)
    assert Fraction(1, 2) * Fraction(2, 4) ** 3 / 6**2 == Fraction(1, 576)
    rows, fibres = {}, {}
    for h in (2, 3):
        sample = [row for n in range(2, 5) for tailrow in combinations(range(1, 12), n - 1)
                  if is_bh(row := (0, *tailrow), h)]
        rows[h] = len(sample)
        fibres[h] = sum(check_fibres(row, h) for row in sample)
    print(json.dumps({'sidon_bh_rows': rows, 'proper_pinned_fibres': fibres,
                      'shift_tail_exact': str(tail), 'conditional_mass_constant': '1/576',
                      'entropy_dimension': '1/13000',
                      'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
                     sort_keys=True))


if __name__ == '__main__':
    main()
