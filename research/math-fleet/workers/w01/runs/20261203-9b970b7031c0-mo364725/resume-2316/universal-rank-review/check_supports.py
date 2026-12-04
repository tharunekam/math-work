"""Exact small support check: maximum matching versus optimal triangular submatrix."""
from collections import Counter
from itertools import combinations
import json


def incidence(n, k):
    cols = list(combinations(range(n), k))
    rows = list(combinations(range(n), k - 1))
    edges = [(j, i) for j, face in enumerate(cols) for i, row in enumerate(rows)
             if set(row) <= set(face)]
    return len(cols), len(rows), edges


def masks(ncols, nrows, edges):
    crows = [0] * ncols
    rcols = [0] * nrows
    for c, r in edges:
        crows[c] |= 1 << r
        rcols[r] |= 1 << c
    return crows, rcols


def matching(crows, nrows):
    owner = [-1] * nrows

    def augment(c, seen):
        targets = crows[c] & ~seen[0]
        while targets:
            bit = targets & -targets
            targets ^= bit
            if bit & seen[0]:
                continue
            seen[0] |= bit
            r = bit.bit_length() - 1
            if owner[r] == -1 or augment(owner[r], seen):
                owner[r] = c
                return True
        return False

    return sum(augment(c, [0]) for c in range(len(crows)))


def triangular(crows):
    # Among orders of a subset of columns S, optimize the number having a row
    # untouched by their predecessors. Such a row witnesses a distinct unit pivot.
    # A triangular submatrix conversely extends to a full order by placing all
    # its selected columns first and sorting them in a triangular order.
    count = 1 << len(crows)
    seen_rows = [0] * count
    optimum = [0] * count
    for chosen in range(1, count):
        bit = chosen & -chosen
        seen_rows[chosen] = seen_rows[chosen ^ bit] | crows[bit.bit_length() - 1]
        last = chosen
        while last:
            bit = last & -last
            last ^= bit
            prev = chosen ^ bit
            fresh = bool(crows[bit.bit_length() - 1] & ~seen_rows[prev])
            optimum[chosen] = max(optimum[chosen], optimum[prev] + fresh)
    return optimum[-1]


def exhaustive(n, k):
    nc, nr, edges = incidence(n, k)
    pairs = Counter()
    for mask in range(1 << len(edges)):
        ce, re = masks(nc, nr, [e for i, e in enumerate(edges) if mask >> i & 1])
        term, tri = matching(ce, len(re)), triangular(ce)
        assert (2*k-1)*tri >= k*term
        pairs[(term, tri)] += 1
    return {'vertices': n, 'column_size': k, 'row_count': nr, 'column_count': nc,
            'edge_deletion_patterns': sum(pairs.values()),
            'counts_by_matching_and_triangular_sizes': {
                f'{term},{tri}': count for (term, tri), count in sorted(pairs.items())}}


def endpoint(k):
    n = 2 * k - 1
    nc, nr, edges = incidence(n, k)
    ce, re = masks(nc, nr, edges)
    r = matching(ce, len(re))
    t = triangular(ce)
    assert r == nc == nr and (2*k-1)*t == k*r
    return {'vertices': n, 'column_size': k, 'matching': r, 'maximum_triangular': t}


if __name__ == '__main__':
    print(json.dumps({'method': 'Exact integer and bit-set dynamic programs. No floating point.',
                      'exhaustive': [exhaustive(4,2), exhaustive(4,3)],
                      'sharp_full_examples': [endpoint(2), endpoint(3)]}, indent=2))
