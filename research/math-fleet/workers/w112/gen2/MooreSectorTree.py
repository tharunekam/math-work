"""Finite sector calculation for the genuine two-ball Moore filling of degrees 2, 3, 5.

Python 3 standard library. All matrix entries and determinants are exact integers.
Coordinates are the two A sectors, three B sectors, and five C sectors.
"""

from functools import cache
from itertools import combinations, combinations_with_replacement

FIRST = (11, 11, 4, 4, 4, 2, 2, 2, 2, 2)
SECOND = (18, 18, 7, 7, 7, 3, 3, 3, 3, 3)
ZERO = (0,) * 10


def mark(i, j):
    return tuple(int(k == i or k == j) for k in range(10))


MARKS = tuple(mark(i, j) for i in range(2) for j in range(2, 10))
G, H = mark(0, 5), mark(1, 6)


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def within(vector, capacity):
    return all(x <= y for x, y in zip(vector, capacity))


def bareiss(rows):
    a = [list(row) for row in rows]
    n = len(a)
    sign, previous = 1, 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        current = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                v = a[i][j] * current - a[i][k] * a[k][j]
                assert v % previous == 0
                a[i][j] = v // previous
        previous = current
    return sign * a[-1][-1]


@cache
def cofactor_tests(prefix):
    # Expand a physical minor along its final column.
    size = len(prefix) + 1
    tests = []
    for indices in combinations(range(10), size):
        rows = [tuple(v[i] for v in prefix) for i in indices]
        cofactors = tuple((-1) ** (i + size - 1) * bareiss(rows[:i] + rows[i + 1:])
                          for i in range(size))
        if any(cofactors):
            tests.append((indices, cofactors))
    return tests


@cache
def has_unit(*columns):
    prefix = (FIRST, SECOND) + columns[:-1]
    final = columns[-1]
    for indices, cofactors in cofactor_tests(prefix):
        value = sum(c * final[i] for i, c in zip(indices, cofactors))
        if abs(value) == 1:
            assert bareiss([[v[i] for v in prefix + (final,)] for i in indices]) == value
            return True
    return False


def fixed_veto(v):
    return any(has_unit(*anchors, v) for anchors in ((), (G,), (H,), (G, H)))


def ordered_path():
    # These three tests use cuts on the first edge, the previous edge and this edge.
    # Previous and current subtree columns may be replaced by previous and their difference.
    layer = {G}
    sizes = [len(layer)]
    for _ in range(2):
        following = set()
        for old in layer:
            for step in MARKS:
                v = add(old, step)
                if not within(v, FIRST):
                    continue
                if has_unit(v) or has_unit(G, v) or has_unit(old, v):
                    continue
                following.add(v)
        layer = following
        sizes.append(len(layer))
    print("path prefix states at sizes 1, 2, 3:", sizes)
    assert not layer


def branching_tree():
    # The root is a leaf of type G, so every other vertex sits in a rooted subtree
    # with at most three children. The remaining ball has capacity FIRST - G.
    cap = tuple(x - y for x, y in zip(FIRST, G))
    leaves = {G, H}
    states = set(leaves)
    rounds = []
    while True:
        old = sorted(states)
        extra = set()
        for degree in (1, 2, 3):
            for children in combinations_with_replacement(old, degree):
                if any(has_unit(x, y) for x, y in combinations(children, 2)):
                    continue
                for step in MARKS:
                    v = add(step, *children)
                    if not within(v, cap) or fixed_veto(v):
                        continue
                    if any(has_unit(child, v) for child in children):
                        continue
                    extra.add(v)
        extra -= states
        rounds.append(len(extra))
        if not extra:
            break
        states.update(extra)
    print("branch closure, new vectors by round including initial leaves:", [2] + rounds)
    print("possible nonroot subtree vectors:")
    for v in sorted(states, key=lambda z: (sum(z), z)):
        print(" ", v)
    assert all(sum(v[:2]) <= 2 for v in states) and cap not in states


if __name__ == "__main__":
    assert all(has_unit(mark(0, j)) for j in range(2, 5))
    assert has_unit(mark(0, 5), mark(0, 6))
    ordered_path()
    branching_tree()
