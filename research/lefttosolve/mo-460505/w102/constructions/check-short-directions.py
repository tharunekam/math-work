"""Finite checks for the 112-short-directions restriction in the 2187-point case."""
from collections import Counter
from itertools import combinations, product
from math import comb


def scale_sum(x, a, y, b):
    return tuple((a * u + b * v) % 3 for u, v in zip(x, y))


def point(x):
    return min(x, tuple(-a % 3 for a in x))


def projective_lines():
    pts = {point(x) for x in product(range(3), repeat=3) if any(x)}
    lines = {frozenset((u, v, point(scale_sum(u, 1, v, 1)), point(scale_sum(u, 1, v, -1))))
             for u, v in combinations(pts, 2)}
    assert len(pts) == len(lines) == 13
    return pts, lines


def local_partitions():
    pts, lines = projective_lines()
    groups = [(L, frozenset(U)) for L in lines for U in combinations(L, 3)]
    counts = Counter()

    def visit(start, selected, used):
        # A vector plane is closed precisely when each modified direction
        # on it belongs to a group whose three directions lie on it.
        if all(any(host != L and U & L for host, U in selected) for L in lines):
            shorts = pts - used
            secants = [L for L in lines if len(shorts & L) == 2]
            assert set().union(*secants) == pts
            counts[len(selected), len(shorts), max(len(shorts & L) for L in lines)] += 1
        for i in range(start, len(groups)):
            host, U = groups[i]
            if used.isdisjoint(U):
                visit(i + 1, selected + [(host, U)], used | U)

    visit(0, [], frozenset())
    assert counts == {(3, 4, 2): 468}
    return dict(counts)


def three_short_closure(sign):
    U = set(product(range(3), repeat=2))
    lines = {frozenset(scale_sum(x, 1, d, i) for i in range(3))
             for x in U for d in [(1, 0), (0, 1), (1, sign)]}
    inside = {(0, 0), (0, 1), (1, 0)}
    while True:
        new = inside.union(*(L for L in lines if len(L & inside) >= 2))
        if new == inside:
            break
        inside = new
    assert inside == U
    return len(inside)


if __name__ == '__main__':
    print("local partition histogram", local_partitions())
    print("two slope hull sizes", [three_short_closure(e) for e in (1, 2)])
    total = 2187*2186*2184 // (27*26*24)
    assert total*(27*26*24) == 2187*2186*2184 and total == 619731
    choices = [(s, t) for s in range(137) for t in range(122)
               if s + 9*t == 1093 and (total - 81*t) % 729 == 0]
    assert choices == [(31, 118), (112, 109)]
    assert [(s, t) for s, t in choices if 6*t <= comb(s, 2)] == [(112, 109)]
    assert 109*4 > (3**6-1)//2
    print("before pair capacity", choices, "after", [(112, 109)])
