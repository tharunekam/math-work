"""Enumerate the 2^16 order-five sign matrices normalized on the first row and column."""
from collections import Counter
from itertools import permutations
import json


def leibniz_terms():
    terms = []
    for p in permutations(range(4)):
        mask = sum(1 << (4 * i + j) for i, j in enumerate(p))
        inversions = sum(x > y for i, x in enumerate(p) for y in p[i + 1 :])
        terms.append((mask, (-1) ** inversions))
    return terms


def main():
    terms = leibniz_terms()
    counts = Counter()
    maximal = None
    best = -1
    for bits in range(1 << 16):
        # Subtracting the all-one first row makes each remaining entry 0 or -2.
        # For order five, (-2)^4=16. The 4x4 Boolean determinant uses Leibniz.
        value = 16 * sum(sign for mask, sign in terms if mask & bits == mask)
        counts[value] += 1
        if abs(value) > best:
            best = abs(value)
            maximal = bits
    witness = [[1] * 5] + [
        [1] + [1 - 2 * ((maximal >> (4 * i + j)) & 1) for j in range(4)]
        for i in range(4)
    ]
    result = dict(
        normalized_matrices=sum(counts.values()),
        determinant_histogram=dict(sorted(counts.items())),
        H5=best,
        maximizing_matrix=witness,
        bound=best * 6**4,
    )
    assert result["normalized_matrices"] == 65536 and best == 48
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
