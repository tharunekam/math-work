"""Exhaust the B3 sets A with 0 = min(A), max(A) <= 28, and |A| <= 6."""

import json
from collections import Counter
from itertools import combinations, combinations_with_replacement


def check_set(a, counts):
    differences = {x - y for x in a for y in a}
    positive = {d for d in differences if d > 0}

    def check_competitors(b, candidates):
        assert any(
            all(x + t in a for x in b) or all(t - x in a for x in b)
            for t in a
        )
        counts["normalized_nonempty_competitors"] += 1
        for j, x in enumerate(candidates):
            remaining = [y for y in candidates[j + 1:] if y - x in differences]
            check_competitors((*b, x), remaining)

    check_competitors((0,), sorted(positive))
    predicted = set()
    for u, v in combinations(a, 2):
        for s, t in combinations(set(a) - {u, v}, 2):
            rect = tuple(sorted((u - s, u - t, v - s, v - t)))
            assert rect not in predicted
            assert rect[-1] - rect[0] == abs(u - v) + abs(s - t)
            predicted.add(rect)
    graph = {
        u: {v for v in differences - {0, u} if u - v in differences}
        for u in differences - {0}
    }
    actual = set()
    for x, y in combinations(graph, 2):
        if y in graph[x]:
            continue
        for u, v in combinations(graph[x] & graph[y], 2):
            if v not in graph[u]:
                actual.add(tuple(sorted((x, y, u, v))))
    assert predicted == actual
    counts["induced_squares"] += len(actual)
    for i, j in combinations(range(len(a)), 2):
        d = a[j] - a[i]
        assert sum(d - x in positive for x in positive) == 2 * (j - i - 1)
        counts["ranked_differences"] += 1
    gaps = set(y - x for x, y in zip(a, a[1:]))
    assert gaps == {d for d in positive if all(d - x not in positive for x in positive)}
    gap_edges = {frozenset((x, y)) for x, y in combinations(gaps, 2) if x + y in positive}
    assert gap_edges == {
        frozenset((v - u, w - v)) for u, v, w in zip(a, a[1:], a[2:])
    }


def main():
    counts = Counter()
    by_size = Counter()
    for m in range(1, 7):
        for other in combinations(range(1, 29), m - 1):
            a = (0, *other)
            sums = [sum(t) for t in combinations_with_replacement(a, 3)]
            if len(set(sums)) == len(sums):
                counts["B3_sets"] += 1
                by_size[m] += 1
                check_set(a, counts)
    print(json.dumps({"range": [0, 28], "counts": counts, "sets_by_size": by_size},
                     sort_keys=True))


if __name__ == "__main__":
    main()
