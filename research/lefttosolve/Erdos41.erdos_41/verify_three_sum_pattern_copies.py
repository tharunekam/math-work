"""Finite sanity checks for colored translated triple-sum patterns."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from operator import itemgetter
from math import comb
from fractions import Fraction


def b3(values):
    triples = [sum(t) for t in combinations_with_replacement(values, 3)]
    return len(set(triples)) == len(triples)


def planted(old, anchors, rows):
    b = max(13, 6 * (max(old) + 1) + 1)
    tags = iter(b ** i for i in range(1, rows + 2 * rows * len(anchors) + 1))
    centers = [next(tags) for _ in range(rows)]
    scale = b ** (rows + 2 * rows * len(anchors) + 1)
    colors = ([], [], [])
    for center in centers:
        for p in anchors:
            u, v = next(tags), next(tags)
            colors[0].append(scale + u)
            colors[1].append(scale + v)
            colors[2].append(scale + center + p - u - v)
    return colors, [3 * scale + t for t in centers]


def fibers(p, colors, signs):
    values = {}
    for vertices in product(*colors):
        s = sum(e * x for e, x in zip(signs, vertices))
        assert s not in values
        values[s] = frozenset(vertices)
    rows = {}
    for s, vertices in values.items():
        for a in p:
            rows.setdefault(s - a, {})[a] = vertices
    for row in rows.values():
        assert len(set().union(*row.values())) == 3 * len(row)
    return rows


def check_projections(rows, colors, r, size, span):
    color = {x: i for i, part in enumerate(colors) for x in part}
    records = []
    for row in rows.values():
        for p, q in permutations(row, 2):
            u = sorted(row[p], key=color.__getitem__)
            v = sorted(row[q], key=color.__getitem__)
            records.append((p, q, *u, *v))
    assert len(records) * span >= r * size * (r * size - span)
    for slots in combinations(range(8), 5):
        get = itemgetter(*slots)
        assert len({get(record) for record in records}) == len(records)
    return len(records)


def check(p, colors, signs, max_k=3):
    rows = fibers(p, colors, signs)
    r, size = len(p), len(colors[0]) * len(colors[1]) * len(colors[2])
    cap = max(map(len, colors))
    span = max(rows) - min(rows) + 1
    assert sum(map(len, rows.values())) == r * size
    records = check_projections(rows, colors, r, size, span)
    nontrivial = 0
    for k in range(1, min(r, max_k) + 1):
        incidences = Counter()
        for row in rows.values():
            for f in combinations(sorted(row), k):
                incidences[f] += 1
        if not incidences:
            assert r * size // span < k
            continue
        f, count = max(incidences.items(), key=lambda t: t[1])
        assert count * comb(r, k) >= span * comb(r * size // span, k)
        if 2 * k * span <= r * size:
            assert count >= span * Fraction(size, 2 * span) ** k
        forbidden = set()
        selected = 0
        for row in rows.values():
            if not all(a in row for a in f):
                continue
            vertices = set().union(*(row[a] for a in f))
            if forbidden.isdisjoint(vertices):
                forbidden.update(vertices)
                selected += 1
        assert count <= selected * 3 * k * k * cap * cap
        nontrivial += int(k > 1 and count > 1)
    return len(rows), nontrivial, records


def main():
    witness = (0, 3, 8, 27, 52, 92, 110, 232, 338, 490, 705, 887, 1188)
    assert b3(witness)
    cases = row_count = repeated = records = 0
    for p in combinations(witness, 4):
        q = [x for x in witness if x not in p]
        for colors in ((q[:3], q[3:6], q[6:]), (q[::3], q[1::3], q[2::3])):
            for signs in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)):
                hits, rich, collision_count = check(p, colors, signs)
                records += collision_count
                cases += 1
                row_count += hits
                repeated += rich
    print(f"{cases} colored signed cases, {row_count} actual translation fibers, {repeated} repeated multi-anchor maxima")
    print(f"{records} ordered collision records checked on all 56 five-slot projections per case")
    for old, anchors, n in [((0, 1, 4, 15, 24), (1, 4, 24), 4), ((3, 8), (3, 8), 5)]:
        colors, translations = planted(old, anchors, n)
        assert b3(sorted(list(old) + sum((list(c) for c in colors), [])))
        rows = fibers(old, colors, (1, 1, 1))
        used = set()
        for z in translations:
            for p in anchors:
                vertices = rows[z][p]
                assert used.isdisjoint(vertices)
                used.update(vertices)
        assert len(used) == 3 * len(anchors) * n
        print(f"planted {len(anchors)} by {n} rectangle, {len(used)} distinct new vertices")


if __name__ == '__main__':
    main()
