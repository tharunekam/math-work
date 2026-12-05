"""Recompute the C19 ⋊ C3 contradiction using matchings and arithmetic midpoints."""
from collections import Counter
from itertools import combinations, product


def distance(x):
    return min(x % 19, -x % 19)


scalars = (1, 7, 11)
cycles = sorted({tuple(sorted((x, 7*x % 19, 11*x % 19))) for x in range(1, 19)})
half_difference = {
    distance(a*r): (j, e, r)
    for j, a in enumerate((1, 2, 4)) for e, r in enumerate(scalars)
}
assert len(half_difference) == 9


def check_internal():
    # Each internally collinear triple may be translated and scaled (the multiplier
    # commutes with 7) so its first two entries are 0 and 1.
    for a in range(2, 19):
        internal = {tuple(sorted((m % 19, (m+r) % 19, (m+r*a) % 19)))
                    for r in scalars for m in range(19)}
        used = [pair for t in internal for pair in combinations(t, 2)]
        if len(set(used)) < len(used):
            continue
        masks = []
        for count in (1, 2):
            for group in combinations(range(6), count):
                points = {0}.union(*(cycles[i] for i in group))
                if all(len(points.intersection(t)) != 2 for t in internal):
                    masks.append(sum(2**i for i in group))
        def covers(left):
            if not left:
                return True
            return any(not (s & ~left) and covers(left ^ s) for s in masks)
        assert not covers(63)


def third(assignment, x, y):
    # 10 is the inverse of 2. Representatives are unordered pairs {-a,+a}.
    j, rotation, scalar = half_difference[distance((x-y)*10)]
    layer, offset = divmod(assignment[j]-19, 19)
    image_layer = 1 + 3*(layer//3) + (layer+rotation) % 3
    image_offset = ((x+y)*10 + scalar*offset) % 19
    return 19*image_layer + image_offset


def classify(assignment):
    row = [third(assignment, 0, y) for y in range(1, 19)]
    if len(set(row)) != 18:
        return "nonmatching"
    has_seven = False
    for cycle in cycles:
        points = (0, *cycle)
        thirds = {third(assignment, x, y) for x, y in combinations(points, 2)}
        if any(third(assignment, x, y) in thirds
               for x in points for y in range(19) if y not in points):
            return "external partner"
        if len(thirds) == 3:
            has_seven = True
    return "seven-point obstruction" if has_seven else "survives"


def assignments():
    for b, c in product(range(19, 76), repeat=2):
        yield (19, b, c)
    for j in range(3):
        for b in range(19, 76):
            v = [19, b]
            v.insert(j, 76)
            yield v


if __name__ == "__main__":
    check_internal()
    counts = Counter(classify(a) for a in assignments())
    assert counts == {"nonmatching": 1734, "external partner": 1680,
                      "seven-point obstruction": 6}
    print("All 17 normalized candidate internal triples excluded.")
    print(dict(counts))
