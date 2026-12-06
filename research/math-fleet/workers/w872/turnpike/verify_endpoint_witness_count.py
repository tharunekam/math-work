"""Exhaustive small-interval checks for the descending B3 exchanges."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb


def sums(values, length):
    return tuple(combinations_with_replacement(values, length))


def is_b3(values):
    triples = sums(values, 3)
    return len({sum(t) for t in triples}) == len(triples)


def normalized(left, right):
    left, right = Counter(left), Counter(right)
    common = left & right
    left, right = left - common, right - common
    return tuple(sorted((tuple(sorted(left.elements())), tuple(sorted(right.elements())))))


def witness(values, a, negative, deleted):
    w = a + deleted - negative
    old = tuple(v for v in values if v != deleted)
    triples = {sum(t): t for t in sums(old, 3)}
    for p in (1, 2):
        for x in sums(old, 3 - p):
            y = triples.get(p * w + sum(x))
            if y is not None:
                assert not (set(x) & set(y))
                relation = normalized((a, deleted) * p + x, (negative,) * p + y)
                assert len(relation[0]) == len(relation[1]) in (4, 5)
                return relation
    raise AssertionError((values, a, negative, deleted))


def check_terminal(values, sites):
    m = len(values)
    parity = Counter(v % 2 for v in values)
    mod3 = Counter(v % 3 for v in values)
    midpoint = {(a + b) // 2 for a, b in combinations(values, 2) if (a + b) % 2 == 0}
    centroid = {sum(t) // 3 for t in sums(values, 3) if sum(t) % 3 == 0
                and len(set(t)) > 1}
    assert not (set(values) & (midpoint | centroid))
    assert len(midpoint) == sum(comb(parity[i], 2) for i in range(2))
    assert len(centroid) == (sum(comb(mod3[i] + 2, 3) for i in range(3))
                             + mod3[0] * mod3[1] * mod3[2] - m)
    assignments = Counter(witness(values, *triple) for w, triple in sites.items()
                          if w not in midpoint and w not in centroid)
    assert sum(assignments.values()) >= len(sites) - len(midpoint) - len(centroid)
    assert all(count <= (48 if len(relation[0]) == 4 else 4)
               for relation, count in assignments.items())
    return sum(assignments.values())


def main():
    total = terminal = labeled_witnesses = 0
    both_terminal = both_witnesses = 0
    for size in range(3, 6):
        for rest in combinations(range(1, 24), size - 1):
            values = (0, *rest)
            if not is_b3(values):
                continue
            total += 1
            sites = {a + c - b: (a, b, c) for a, b, c in combinations(values, 3)}
            assert len(sites) == comb(size, 3)
            assert not set(sites).intersection(values)
            if any(is_b3(tuple(sorted((set(values) - {c}) | {w})))
                   for w, (_, _, c) in sites.items()):
                continue
            terminal += 1
            labeled_witnesses += check_terminal(values, sites)
            extra = {a + b - c: (a, c, b) for a, b, c in combinations(values, 3)
                     if a + b >= c}
            assert not set(extra).intersection(sites)
            assert not set(extra).intersection(values)
            if any(is_b3(tuple(sorted((set(values) - {b}) | {w})))
                   for w, (_, _, b) in extra.items()):
                continue
            both_terminal += 1
            both_witnesses += check_terminal(values, sites | extra)
    print(f"Normalized B3 sets: {total}")
    print(f"Terminal sets: {terminal}")
    print(f"Indexed order-four/five witnesses after exclusions: {labeled_witnesses}")
    print(f"Terminal for both moves: {both_terminal}")
    print(f"Indexed order-four/five witnesses for both moves: {both_witnesses}")


if __name__ == "__main__":
    main()
