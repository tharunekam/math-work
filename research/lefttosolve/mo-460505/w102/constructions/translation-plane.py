"""A 27-point candidate plane and a necessary test for every such translation plane."""

from collections import Counter
from itertools import combinations, product
import json

POINTS = tuple(product(range(3), repeat=3))
ZERO = (0, 0, 0)


def add(x, y):
    return tuple((a+b) % 3 for a, b in zip(x, y))


def negative(x):
    return tuple(-a % 3 for a in x)


def direction(x):
    return min(x, negative(x))


DIRECTIONS = tuple(sorted({direction(x) for x in POINTS if x != ZERO}))
PROJECTIVE_LINES = {
    frozenset((a, b, direction(add(a, b)), direction(add(a, negative(b)))))
    for a, b in combinations(DIRECTIONS, 2)
}


def count_direction_partitions():
    """Partition 13 directions into singleton native directions and collinear triples."""
    parts = [(line, frozenset(t)) for line in sorted(PROJECTIVE_LINES, key=sorted)
             for t in combinations(sorted(line), 3)]
    counts = Counter()

    def extend(start, chosen, used):
        closed = sum(all(host == line or not (group & line) for host, group in chosen)
                     for line in PROJECTIVE_LINES)
        counts[len(chosen), closed] += 1
        for index in range(start, len(parts)):
            host, group = parts[index]
            if not group & used:
                extend(index+1, chosen + [(host, group)], used | group)

    extend(0, [], frozenset())
    return {f"{long_orbits} long, {closed} closed vector planes": count
            for (long_orbits, closed), count in sorted(counts.items())}


SEEDS = (((0, 1, 0), (1, 0, 2)),
         ((0, 1, 1), (2, 2, 0)),
         ((0, 0, 1), (2, 2, 2)))


def translation_plane(signs):
    seen_directions = set()
    orbits = []
    for (a, b), invert in zip(SEEDS, signs):
        if invert:
            a, b = negative(a), negative(b)
        used = {direction(a), direction(b), direction(add(a, negative(b)))}
        assert len(used) == 3 and not seen_directions & used
        seen_directions.update(used)
        orbits.append((ZERO, a, b))
    for a in set(DIRECTIONS) - seen_directions:
        orbits.append((ZERO, a, negative(a)))
    blocks = {tuple(sorted(POINTS.index(add(x, y)) for y in seed))
              for seed in orbits for x in POINTS}
    assert len(blocks) == 117
    products = {}
    for a, b, c in blocks:
        for i, j, k in ((a, b, c), (a, c, b), (b, c, a)):
            assert (i, j) not in products
            products[i, j] = products[j, i] = k
    assert len(products) == 27*26
    return products


def triangle_size(products, a, b):
    hull, known = [0, a, b], {0, a, b}
    for index, x in enumerate(hull):
        for y in hull[:index]:
            z = products[x, y]
            if z not in known:
                hull.append(z)
                known.add(z)
    return len(hull)


def report():
    counts = {}
    for signs in product((False, True), repeat=3):
        products = translation_plane(signs)
        hist = Counter(triangle_size(products, a, b) for a, b in combinations(range(1, 27), 2))
        assert hist == {3: 13, 27: 312}
        counts["".join(str(int(s)) for s in signs)] = dict(sorted(hist.items()))
    return {"seeds": SEEDS, "rooted_triangle_hulls": counts,
            "direction_partitions": count_direction_partitions()}


if __name__ == "__main__":
    print(json.dumps(report(), indent=2))
