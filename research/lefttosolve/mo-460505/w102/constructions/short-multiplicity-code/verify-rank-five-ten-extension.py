"""Check that each ternary rank-five ten-set with independent four-subsets extends."""
from collections import Counter
from itertools import combinations, product
from functools import lru_cache
import json


def normalized(x):
    for t in x:
        if t:
            return tuple((t * c) % 3 for c in x)
    raise ValueError("zero vector")


vectors = sorted({normalized(x) for x in product(range(3), repeat=5) if any(x)})
indices = {x: i for i, x in enumerate(vectors)}
basis = [indices[tuple(int(i == j) for i in range(5))] for j in range(5)]
full = (1 << 121) - 1


@lru_cache(maxsize=None)
def span_mask(a, b, c):
    x, y, z = vectors[a], vectors[b], vectors[c]
    span = set()
    for u, v, w in product(range(3), repeat=3):
        point = tuple((u*i + v*j + w*k) % 3 for i, j, k in zip(x, y, z))
        if any(point):
            span.add(indices[normalized(point)])
    assert len(span) == 13
    return sum(1 << i for i in span)


def traverse(chosen, start, blocked, counts):
    if len(chosen) == 10:
        counts[(full & ~blocked).bit_count()] += 1
        return
    options = full & ~blocked & ~(2**start - 1)
    while options:
        bit = options & -options
        i = bit.bit_length() - 1
        updated = blocked
        for a, b in combinations(chosen, 2):
            updated |= span_mask(*sorted((a, b, i)))
        traverse(chosen + [i], i+1, updated, counts)
        options ^= bit


if __name__ == "__main__":
    blocked = 0
    for t in combinations(basis, 3):
        blocked |= span_mask(*sorted(t))
    counts = Counter()
    traverse(basis, 0, blocked, counts)
    assert 0 not in counts and counts
    print(json.dumps({"basis_normalized_ten_sets_by_number_of_extensions": dict(sorted(counts.items()))}))
