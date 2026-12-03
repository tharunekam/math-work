"""Check the fixed Q4 tables, sparse conflict cliques, and Q60 totals exactly."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


MATCH = (
    (0, 0, 2, 3, 3, 1, 2, 1, 1, 2, 1, 3, 3, 2, 0, 0),
    (1, 3, 1, 2, 0, 0, 3, 2, 2, 3, 0, 0, 2, 1, 3, 1),
)


def core_check():
    assert all(a != b for a, b in zip(*MATCH))
    for missing in MATCH:
        assert len(missing) == 16
        for z, i in enumerate(missing):
            assert missing[z ^ (1 << i)] == i
        face_counts = Counter()
        for a, b in combinations(range(4), 2):
            for z in range(16):
                if z & ((1 << a) | (1 << b)):
                    continue
                removed = sum(
                    missing[v] == i for v, i in
                    ((z, a), (z, b), (z ^ (1 << a), b), (z ^ (1 << b), a))
                )
                face_counts[removed] += 1
        assert face_counts == {1: 24}


def sparse_check():
    offsets = (0, 1, 3, 9)
    blocks = [[((c + offset) % 13, label) for label, offset in enumerate(offsets)]
              for c in range(13)]
    owner = {}
    for block in blocks:
        for (i, a), (j, b) in combinations(block, 2):
            assert (i, j) not in owner
            owner[i, j], owner[j, i] = a, b
    assert len(owner) == 13 * 12
    directions = [(i, a) for i in range(13) for a in range(4)]
    edges = set()
    old_empty = old_opposite = 0
    for x, y in combinations(directions, 2):
        i, a = x
        j, b = y
        if i != j and (a, b) == (owner[i, j], owner[j, i]):
            edges.add(frozenset((x, y)))
        i_edges = (a == 0) + (a == owner.get((i, j), 0))
        j_edges = (b == 0) + (b == owner.get((j, i), 0))
        assert (i_edges, j_edges) != (2, 2)
        if i_edges == j_edges == 0:
            old_empty += 1
        if (i_edges, j_edges) in ((2, 0), (0, 2)):
            old_opposite += 1
    expected = {frozenset(pair) for block in blocks for pair in combinations(block, 2)}
    assert edges == expected
    assert Counter(v for block in blocks for v in block) == Counter(directions)
    assert all(any(label != 0 for _, label in pair) for pair in edges)
    assert (old_empty, old_opposite) == (429, 117)
    return old_empty, old_opposite


def full_counts():
    histogram = Counter()
    for y in range(16):
        for z in range(16):
            for w in range(53):
                h = (w + z.bit_count()) % 2
                active_old = 13 if y == 0 else (w if h else 52 - w)
                full_parity = (h + y.bit_count()) % 2
                active_outer = y.bit_count() if full_parity else 4 - y.bit_count()
                histogram[active_old + 3 + active_outer] += comb(52, w)
    vertices = sum(histogram.values())
    twice_edges = sum(d * count for d, count in histogram.items())
    adj_pairs = sum(comb(d, 2) * count for d, count in histogram.items())
    assert vertices == 2**60
    assert twice_edges % 2 == 0
    edges = twice_edges // 2
    defect = comb(60, 2) * 2**58 - 59 * edges + adj_pairs
    return Fraction(twice_edges, vertices), edges, defect


if __name__ == "__main__":
    core_check()
    print("core tables: 2 x 24 faces with one missing edge; missing axes differ at every vertex")
    empty_old, opp_old = sparse_check()
    print("13 normalized sparse conflict cliques; old-face empty/opposite incidences:", empty_old, opp_old)
    empty = (empty_old + 26) * 2**54
    opposite = (opp_old + 78) * 2**54
    print("full-cube empty and opposite-only faces:", empty, opposite)
    average, edges, defect = full_counts()
    print("mean degree:", average)
    print("edges:", edges)
    print("D:", defect)
    print("D per vertex:", Fraction(defect, 2**60))
    assert average == Fraction(483, 16)
    assert edges == 483 * 2**55
    assert defect == 65 * 2**56
    assert empty - opposite == defect
