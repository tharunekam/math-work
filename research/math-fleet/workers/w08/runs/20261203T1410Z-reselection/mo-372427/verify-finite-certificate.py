"""Check the n=4 separating functional using exact rational arithmetic."""
from fractions import Fraction
from itertools import permutations, product
from math import prod

VERTICES = range(4)
ROOT = 4
SAMPLES = range(3, 12)
WEIGHTS = (1, -120, 2800, -24500, 102900, -230496, 282240, -178200, 45375)


def root_paths(parent):
    supports = []
    for vertex in VERTICES:
        current = vertex
        path = set()
        for _ in VERTICES:
            if current != ROOT:
                path.add(current)
                current = parent[current]
        if current != ROOT:
            return None
        supports.append(path)
    return supports


def reciprocal_product(supports, sample):
    coordinates = (1, 1, 1, sample - 2)
    denominator = prod(sum(coordinates[i] for i in subset) for subset in supports)
    return Fraction(1, denominator)


def rational_sum(supports):
    return sum(w * reciprocal_product(supports, j) for w, j in zip(WEIGHTS, SAMPLES))


def incidence_determinant(supports):
    value = 0
    for columns in permutations(VERTICES):
        inversions = sum(columns[i] > columns[j] for i in VERTICES for j in range(i + 1, 4))
        value += (-1) ** inversions * prod(columns[i] in supports[i] for i in VERTICES)
    return value


rooted = 0
patterns = set()
for parent in product(range(5), repeat=4):
    supports = root_paths(parent)
    if supports is None:
        continue
    rooted += 1
    assert rational_sum(supports) == 0, parent
    patterns.add(tuple(sorted((3 in subset, len(subset - {3})) for subset in supports)))

witness = ({0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {3})
value = incidence_determinant(witness) * rational_sum(witness)
assert (rooted, len(patterns), value) == (125, 25, Fraction(1, 71280))
print(f"625 parent maps, {rooted} rooted, {len(patterns)} denominator patterns, witness {value}")
