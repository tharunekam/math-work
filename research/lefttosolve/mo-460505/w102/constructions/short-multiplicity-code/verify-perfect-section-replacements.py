"""Enumerate the replacement lines in a ternary perfect eleven-cap section at W=49."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
import json


def normal(v):
    first = next(x for x in v if x)
    return tuple((first * x) % 3 for x in v)


def projective_line(x, y):
    u = normal(tuple((a + b) % 3 for a, b in zip(x, y)))
    v = normal(tuple((a - b) % 3 for a, b in zip(x, y)))
    return tuple(sorted((x, y, u, v)))


def geometry():
    cap = [
        (1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0),
        (0, 0, 0, 1, 0), (0, 0, 0, 0, 1), (1, 1, 1, 1, 0),
        (1, 2, 1, 0, 1), (0, 1, 2, 1, 1), (1, 0, 2, 2, 1),
        (1, 2, 2, 1, 2), (1, 1, 0, 2, 2),
    ]
    points = sorted({normal(v) for v in product(range(3), repeat=5) if any(v)})
    lines = sorted({projective_line(x, y) for x, y in combinations(points, 2)})
    ordinary = {}
    for e, (x, y) in enumerate(combinations(cap, 2)):
        within = [p for p in projective_line(x, y) if p not in (x, y)]
        assert not set(within).intersection(ordinary)
        for side, p in enumerate(within):
            ordinary[p] = 2 * e + side
    assert len(ordinary) == 110 and len(points) == 121 and len(lines) == 1210
    candidates = []
    for line in lines:
        cells = [ordinary[p] for p in line if p in ordinary]
        if len(cells) > 2:
            labels = {cell // 2 for cell in cells}
            assert len(labels) == len(cells)
            candidates.append((sum(1 << c for c in cells), sum(1 << e for e in labels)))
    assert Counter(mask.bit_count() for mask, _ in candidates) == {3: 330, 4: 825}
    return candidates


def census(candidates):
    result = Counter()
    example = {}
    rows = []
    pairs = []
    for j, (cells, labels) in enumerate(candidates):
        pairs.append([j, cells, labels])
    def accept(m, selection):
        cells = 0
        labels = 0
        p = 0
        for j in selection:
            points, edges = candidates[j]
            assert not points & cells
            cells |= points
            labels |= edges
            p += points.bit_count() == 4
        used = labels.bit_count()
        if used > m:
            return
        key = (m, p, used)
        result[key] += comb(55 - used, m - used)
        example.setdefault(key, list(selection))

    accept(2, ())
    for j, _, _ in pairs:
        accept(3, (j,))
    # For three lines there are at least nine ordinary points and at most five
    # secant labels. At least four label repetitions occur across three pairs
    # of lines. Some pair must share two or more of its secant labels.
    three = set()
    for (i, u, a), (j, v, b) in combinations(pairs, 2):
        if u & v:
            continue
        accept(4, (i, j))
        if (a & b).bit_count() < 2 or (a | b).bit_count() > 5:
            continue
        for k, w, c in pairs:
            if (u | v) & w or (a | b | c).bit_count() > 5:
                continue
            three.add(tuple(sorted((i, j, k))))
    for triad in three:
        accept(5, triad)

    # Four replacement lines must use twelve ordinary cells in six omitted
    # secants, so all are tangents and every occupied cell has its mate.
    tangents = [i for i, u, _ in pairs if u.bit_count() == 3]
    options = defaultdict(list)
    for j in tangents:
        mask = candidates[j][0]
        while mask:
            bit = mask & -mask
            options[bit].append(j)
            mask ^= bit
    even = sum(1 << (2 * e) for e in range(55))
    four = set()

    def complete(chosen, cells, labels):
        mates = ((cells & even) << 1) | ((cells >> 1) & even)
        open_cells = mates & ~cells
        if len(chosen) == 4:
            if not open_cells:
                assert labels.bit_count() == 6
                four.add(tuple(sorted(chosen)))
            return
        # A closed proper subfamily is allowed. Seed its next component
        # using any tangent, to avoid assuming the matching is connected.
        next_choices = options[open_cells & -open_cells] if open_cells else tangents
        for j in next_choices:
            u, a = candidates[j]
            if cells & u or (labels | a).bit_count() > 6:
                continue
            complete(chosen + (j,), cells | u, labels | a)

    complete((), 0, 0)
    for tetrad in four:
        accept(6, tetrad)
    for (m, p, used), count in sorted(result.items()):
        rows.append(dict(missing_secants=m, passants=p, used_labels=used,
                         packings=count, first_lines=example[(m, p, used)]))
    return rows


if __name__ == "__main__":
    print(json.dumps(census(geometry()), indent=2))
