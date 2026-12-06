"""Check finite cyclic marker counts directly from W253's vertex labels."""

from collections import Counter, deque
from functools import cache
from itertools import combinations
import json
from math import comb, gcd, prod


def label(vertex, direction, length):
    layer, position = divmod(vertex, length)
    if layer < 3:
        return (position - layer * direction) % length
    return length + vertex - 3 * length


def enumerate_subsets(length, extras):
    vertices = 3 * length + extras
    edge_marks = {}
    for u, v in combinations(range(vertices), 2):
        marks = [h for h in range(length) if label(u, h, length) == label(v, h, length)]
        assert len(marks) <= 1
        edge_marks[u, v] = (1 << marks[0]) if marks else 0

    fixed = [Counter() for _ in range(length)]
    all_absent = Counter()
    presence = bytearray(1 << vertices)
    for subset in range(1 << vertices):
        if subset:
            v = subset.bit_length() - 1
            smaller = subset ^ (1 << v)
            seen = presence[smaller]
            adjacent = smaller
            while adjacent:
                bit = adjacent & -adjacent
                seen |= edge_marks[bit.bit_length() - 1, v]
                adjacent ^= bit
            presence[subset] = seen
        size = subset.bit_count()
        for h in range(length):
            if not presence[subset] & (1 << h):
                fixed[h][size] += 1
        if not presence[subset]:
            all_absent[size] += 1

    for size in range(vertices + 1):
        single_count = sum(comb(length, k) * 3**k * comb(extras, size - k)
                           for k in range(min(size, length) + 1))
        full_count = 3 * comb(length + extras, size) - 2 * comb(extras, size)
        assert all(counts[size] == single_count for counts in fixed)
        assert all_absent[size] == full_count
    assert fixed[0][length + extras] == 3**length
    assert all_absent[length + extras] == 3
    return {"L": length, "extras": extras, "subsets": len(presence),
            "single_maximum": fixed[0][length + extras],
            "all_absent_maximum": all_absent[length + extras]}


def count_matchings(rows):
    """Count perfect matchings by assigning actual column labels without replacement."""
    @cache
    def visit(used):
        if used.bit_count() == len(rows):
            return 1
        free = rows[used.bit_count()] & ~used
        total = 0
        while free:
            bit = free & -free
            total += visit(used | bit)
            free ^= bit
        return total
    return visit(0)


def double_count(length, h, g):
    adjacent = [set() for _ in range(length)]
    reverse = [set() for _ in range(length)]
    for vertex in range(3 * length):
        u = label(vertex, h, length)
        v = label(vertex, g, length)
        assert v not in adjacent[u]
        adjacent[u].add(v)
        reverse[v].add(u)
    unseen = set(range(length))
    counts = []
    while unseen:
        rows = set()
        columns = set()
        queue = deque([min(unseen)])
        while queue:
            row = queue.popleft()
            if row in rows:
                continue
            rows.add(row)
            for col in adjacent[row] - columns:
                columns.add(col)
                queue.extend(reverse[col] - rows)
        unseen -= rows
        assert len(rows) == len(columns)
        column_id = {col: i for i, col in enumerate(sorted(columns))}
        masks = [sum(1 << column_id[col] for col in adjacent[row]) for row in sorted(rows)]
        counts.append((len(rows), count_matchings(masks)))
    return counts


def lucas(n):
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def main():
    subset_rows = [enumerate_subsets(L, e) for L in (1, 3, 5) for e in range(3)]
    pair_rows = []
    for length in (*range(3, 20, 2), 21, 25, 27, 45, 63):
        groups = {}
        for h, g in combinations(range(length), 2):
            t = gcd(length, g - h)
            n = length // t
            if n > 19:
                continue
            components = double_count(length, h, g)
            assert sorted(components) == [(n, lucas(n) + 2)] * t
            actual = prod(count for _, count in components)
            assert actual == (lucas(n) + 2)**t
            if t not in groups:
                groups[t] = {"L": length, "gcd": t, "component_length": n,
                             "pairs_checked": 0, "maximum_sets": actual}
            groups[t]["pairs_checked"] += 1
        pair_rows.extend(groups.values())
    return {
        "source_commit": "86e97afaa815bc502342499c8cc9bf9d2a58eb74",
        "triangle_directions_blob": "af649fc10b2203730c0b56da612dfa03e745a6bc",
        "triangle_palette_blob": "8441ffc9ab280743f9822b321928ef6a666e44e7",
        "subset_inputs": sum(row["subsets"] for row in subset_rows),
        "pair_inputs": sum(row["pairs_checked"] for row in pair_rows),
        "subset_rows": subset_rows,
        "direction_pair_classes": pair_rows,
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
