"""Check the maximum-set exchange profile on all labelled triangle-free graphs up to order six."""
from collections import Counter
from itertools import combinations
from enumerate import triangle_free_graphs
import json


def bits(vertices):
    while vertices:
        bit = vertices & -vertices
        vertices ^= bit
        yield bit.bit_length() - 1


def check(rows, counts):
    n = len(rows)
    ind = [s for s in range(1 << n) if all((rows[x] & s) == 0 for x in bits(s))]
    a = max(s.bit_count() for s in ind)
    for s in ind:
        if s.bit_count() != a:
            continue
        counts['maximum_sets'] += 1
        profile = Counter(rows[v] & s for v in range(n) if not s >> v & 1)
        assert not profile[0]
        for i in bits(s):
            bit = 1 << i
            singleton = profile[bit]
            extras = sum(max(0, profile[bit | 1 << j] - 1) for j in bits(s ^ bit))
            assert singleton + extras <= 1
        for i, j, ell in combinations(bits(s), 3):
            pairs = [profile[(1 << i) | (1 << j)], profile[(1 << i) | (1 << ell)],
                     profile[(1 << j) | (1 << ell)]]
            assert min(pairs) == 0 or sum(pairs) == 3
        counts['sets_with_doubled_pair'] += any(m == 2 and p.bit_count() == 2
                                                 for p, m in profile.items())
        for x in ind:
            if s & x:
                continue
            support = 0
            for v in bits(x):
                support |= rows[v] & s
            assert x.bit_count() <= support.bit_count()
            counts['exchanges'] += 1
    counts['graphs'] += 1


if __name__ == '__main__':
    result = {}
    for n in range(7):
        counts = Counter()
        for row in triangle_free_graphs(n):
            check(row, counts)
        result[n] = dict(counts)
    print(json.dumps(result, indent=2))
