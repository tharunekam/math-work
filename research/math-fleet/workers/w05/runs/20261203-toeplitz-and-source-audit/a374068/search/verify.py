"""Independently recompute published candidate minima with exact Ryser inclusion-exclusion."""
from functools import cache
from math import prod
from pathlib import Path
import sys

PRIMES = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71)

@cache
def ryser(diagonals):
    n = len(diagonals) + 1
    first = (0, *diagonals)
    cols = [[first[abs(row - col)] for row in range(n)] for col in range(n)]
    sums = [0] * n
    total = 0
    prev = 0
    for k in range(1, 1 << n):
        gray = k ^ (k >> 1)
        flip = gray ^ prev
        column = cols[flip.bit_length() - 1]
        if gray & flip:
            sums = [s + a for s, a in zip(sums,column)]
        else:
            sums = [s - a for s, a in zip(sums,column)]
        product = prod(sums)
        total += -product if (n+k) % 2 else product
        prev = gray
    return total


def main(paths):
    source_terms = [1,0,4,24,529]
    assert ryser(()) == source_terms[1]
    for n in range(2,5):
        assert ryser(PRIMES[:n-1]) == source_terms[n]
    for path in paths:
        for line in Path(path).read_text().splitlines():
            if not line:
                continue
            if line.startswith('WITNESS'):
                raise RuntimeError('New witness needs independent direct arithmetic review')
            fields = dict(f.split('=', 1) for f in line.split())
            n = int(fields['n'])
            base = PRIMES[:n-1]
            assert int(fields['base']) == ryser(base), (n, fields)
            if 'best_order' in fields:
                order = tuple(int(v) for v in fields['best_order'].split(',') if v)
                assert tuple(sorted(order)) == base
                assert int(fields['best_other']) == ryser(order), (n, fields)
                assert int(fields['min_gap']) == ryser(order) - ryser(base)
            print(path, n, 'verified', flush=True)
    print('distinct exact permanents recomputed:', ryser.cache_info().currsize)

if __name__ == '__main__':
    main(sys.argv[1:])
