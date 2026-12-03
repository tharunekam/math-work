"""Enumerate absolute orders <=7 of square minors of any simplex boundary.

Usage: python simplex_minors.py --max-order 7 --output path/to/result.json
Only connected patterns of rows with no sparse row or column require enumeration.
See POSITIVE-CASES.md for the reduction to this finite search.
"""
import argparse
from collections import Counter
from itertools import chain, combinations, permutations, product
import json
from pathlib import Path


def extensions(row_count, patterns):
    """Add a facet adjacent to an existing facet, modulo vertex relabeling."""
    all_present = (1 << row_count) - 1
    next_bit = 1 << row_count
    for parent in range(row_count):
        # Constant membership patterns were removed in the parent. At most one
        # previously common and one previously unused vertex can change status.
        in_parent = {p for p in patterns if p & (1 << parent)} | {all_present}
        outside_parent = (set(patterns) - in_parent) | {0}
        for lost, gained in product(in_parent, outside_parent):
            multiplicities = Counter(patterns)
            if lost == all_present:
                multiplicities[lost] += 1
            if gained == 0:
                multiplicities[gained] += 1
            new_patterns = []
            for mask, count in multiplicities.items():
                continued = mask | (next_bit if mask & (1 << parent) else 0)
                changed = mask == lost or mask == gained
                new_patterns.extend([continued] * (count - int(changed)))
                if changed:
                    new_patterns.append(continued ^ next_bit)
            child = tuple(sorted(p for p in new_patterns if p not in (0, 2 * next_bit - 1)))
            if len(set(facets(child, row_count + 1))) == row_count + 1:
                yield child


def facets(patterns, count):
    """Transpose vertex-membership masks into facet-membership masks."""
    return [sum(1 << v for v, p in enumerate(patterns) if p & (1 << i)) for i in range(count)]


def canonical(row_count, patterns):
    """Return the lexicographically first labeled incidence pattern within color classes."""
    colors = [0] * row_count
    while True:
        vertex_color = {p: tuple(sorted(colors[i] for i in range(row_count) if p & (1 << i)))
                        for p in set(patterns)}
        signatures = [(colors[i], tuple(sorted(vertex_color[p] for p in patterns if p & (1 << i))))
                      for i in range(row_count)]
        names = {signature: j for j, signature in enumerate(sorted(set(signatures)))}
        refined = [names[s] for s in signatures]
        if len(set(refined)) == len(set(colors)):
            colors = refined
            break
        colors = refined
    classes = [[i for i, c in enumerate(colors) if c == col] for col in sorted(set(colors))]
    best = None
    for orders in product(*(permutations(group) for group in classes)):
        order = tuple(chain.from_iterable(orders))
        labeled = tuple(sorted(sum(1 << j for j, i in enumerate(order) if p & (1 << i))
                               for p in patterns))
        if best is None or labeled < best:
            best = labeled
    return best


def abs_determinant(matrix):
    """Use fraction-free elimination. Row exchanges only affect the unused sign."""
    a = [row.copy() for row in matrix]
    n = len(a)
    prev = 1
    for j in range(n - 1):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return 0
        a[pivot], a[j] = a[j], a[pivot]
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                numerator = a[i][k] * a[j][j] - a[i][j] * a[j][k]
                assert numerator % prev == 0
                a[i][k] = numerator // prev
        prev = a[j][j]
    return abs(a[-1][-1])


def incidence(row, column):
    if row & ~column:
        return 0
    removed = row ^ column
    return (-1) ** ((row & (removed - 1)).bit_count())


def census(order, families):
    histogram = Counter()
    witnesses = {}
    for family in families:
        rows = facets(family, order)
        top_size = rows[0].bit_count() + 1
        tops = sorted({a | b for a, b in combinations(rows, 2) if (a | b).bit_count() == top_size})
        for columns in combinations(tops, order):
            matrix = [[incidence(a, b) for b in columns] for a in rows]
            if any(sum(map(abs, row)) < 2 for row in matrix):
                continue
            value = abs_determinant(matrix)
            histogram[value] += 1
            witnesses.setdefault(value, [rows, columns, matrix])
    return {'k': order, 'connected_row_family_isotypes': len(families),
            'nonsparse_submatrices': sum(histogram.values()), 'det_histogram': dict(histogram),
            'witnesses': witnesses}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-order', type=int, default=7)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    families = {()}
    report = []
    for order in range(2, args.max_order + 1):
        children = {child for previous in families for child in extensions(order - 1, previous)}
        families = {canonical(order, child) for child in children}
        result = census(order, families)
        report.append(result)
        print(order, result['connected_row_family_isotypes'], result['det_histogram'], flush=True)
    args.output.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
