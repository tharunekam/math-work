#!/usr/bin/env python3
"""Check every equality pattern of three proper signed records with distinct negatives."""
from collections import Counter
from itertools import combinations
import json


def restricted_growth(prefix=()):
    if len(prefix) == 9:
        yield prefix
        return
    for x in range(max(prefix, default=-1) + 2):
        yield from restricted_growth(prefix + (x,))


def main():
    tested = Counter()
    partitions = 0
    for pattern in restricted_growth():
        partitions += 1
        records = [pattern[i:i+3] for i in (0, 3, 6)]
        if any(c in (a, b) for a, b, c in records) or len({c for _, _, c in records}) < 3:
            continue
        size = max(pattern) + 1
        vectors = []
        for a, b, c in records:
            v = [0] * size
            v[a] += 1
            v[b] += 1
            v[c] -= 1
            vectors.append(v)
        left = [a-b for a, b in zip(vectors[0], vectors[1])]
        right = [a-b for a, b in zip(vectors[0], vectors[2])]
        assert any(left[i]*right[j] != right[i]*left[j] for i, j in combinations(range(size), 2))
        tested[size] += 1
    assert partitions == 21147
    print(json.dumps({"set_partitions": partitions, "independent_rank_two_by_sites": dict(sorted(tested.items())), "total": sum(tested.values())}, sort_keys=True))


if __name__ == "__main__":
    main()
