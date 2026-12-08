"""One coordinate-column representative per GL(r,2) and coordinate-permutation orbit."""
from itertools import combinations_with_replacement, product
import sys


def group(r):
    q = 1 << r
    for basis in product(range(1,q), repeat=r):
        lookup = [0]
        for u in basis:
            lookup += [v ^ u for v in lookup]
        if len(set(lookup)) == q:
            yield lookup


def orbits(n, r):
    q = 1 << r
    group_elements = list(group(r))
    seen = set()
    for columns in combinations_with_replacement(range(q),n):
        if columns in seen:
            continue
        orbit = {tuple(sorted(g[c] for c in columns)) for g in group_elements}
        seen.update(orbit)
        span = {0}
        for c in columns:
            span |= {s ^ c for s in span}
        if len(span) == q:
            yield columns


if __name__ == '__main__':
    n, r = map(int,sys.argv[1:3])
    for columns in orbits(n,r):
        print(''.join(map(str,columns)))
