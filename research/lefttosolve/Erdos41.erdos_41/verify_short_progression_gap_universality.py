"""Audit the exact all-stride gap prescription, interval cardinality and two-walk graph bound."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import isqrt

from verify_double_fibre_spectra import prime_after


def construct(n, h, stride, gaps):
    limit = 2 * h + n
    p = prime_after(3 * limit)
    guard = prime_after(max(3 * (limit + 1), h + limit + 1, isqrt(stride) + 1))
    if stride % guard == 0:
        guard = prime_after(guard)
    parameters = [s * d for d in gaps for s in (-1, 1)]
    parameters.extend(range(2 * h + 1, 2 * h + 1 + n - 2 * len(gaps)))
    row = []
    for y in parameters:
        d = abs(y)
        e = (limit + d) % 2
        field = pow(d, 4, p) + 4 * p * pow(d, 2, p)
        row.append(guard * (4 * field + e) + stride * ((limit + y + e) // 2))
    return sorted(row)


def verify_row(row, h, stride, gaps):
    labels = [sum(s) for s in combinations_with_replacement(row, 3)]
    assert len(set(labels)) == len(labels)
    endpoints = Counter()
    captured = []
    for x, y in combinations(row, 2):
        gap, remainder = divmod(y-x, stride)
        if remainder == 0 and 1 <= gap <= h:
            captured.append(gap)
            endpoints.update((x,y))
    assert sorted(captured) == gaps
    assert all(value == 1 for value in endpoints.values())
    return len(labels)


def progression_sum(row, m, stride):
    return len({x + stride * j for x in row for j in range(1, m + 1)})


def theorem_checks():
    rows = labels = expanded = 0
    for h in range(1, 12):
        for mask in range(1 << h):
            gaps = [i + 1 for i in range(h) if mask >> i & 1]
            if any(d + e in gaps for d in gaps for e in gaps):
                continue
            for extra in (0, 2):
                n = 2 * len(gaps) + extra
                if n == 0:
                    continue
                for stride in (1, 2, 11, 113, 360360, 999983):
                    row = construct(n, h, stride, gaps)
                    labels += verify_row(row, h, stride, gaps)
                    m = h + 1
                    cardinality = progression_sum(row, m, stride)
                    assert cardinality == n * m - sum(m - d for d in gaps)
                    assert cardinality >= n * m - m**2 // 4
                    if gaps == list(range(1, 2 * min(n // 2, m // 2), 2)):
                        k = len(gaps)
                        assert cardinality == n * m - k * (m - k)
                        expanded += 1
                    rows += 1
    print(f"{rows} prescribed ordinary B3 rows, {labels} distinct repeated-term sums")
    print(f"{rows} exact progression expansions, {expanded} attained odd-gap formulas")


def graph_checks():
    total = equality = 0
    for n in range(1, 7):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            adjacency = [set() for _ in range(n)]
            edges = [e for i, e in enumerate(possible) if mask >> i & 1]
            for x, y in edges:
                adjacency[x].add(y)
                adjacency[y].add(x)
            bad = sum(len(adjacency[x]) + len(adjacency[y]) > 2 for x, y in edges)
            two = sum(bool(adjacency[x] & adjacency[y]) for x, y in possible)
            assert bad <= 2 * two
            equality += bad == 2 * two and bad > 0
            total += 1
    print(f"{total} simple graphs; {equality} nonempty equality cases in the two-walk bound")


if __name__ == "__main__":
    theorem_checks()
    graph_checks()
