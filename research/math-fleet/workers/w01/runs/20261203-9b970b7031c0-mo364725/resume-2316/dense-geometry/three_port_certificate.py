"""Classify bad minors of three genuine triangle boundaries and one quadrilateral."""
from collections import Counter
from itertools import combinations, permutations
import json


def triangle_family_key(faces):
    vertices = set().union(*faces)
    masks = [tuple(int(v in f) for f in faces) for v in vertices]
    return min(tuple(sorted(tuple(mask[i] for i in p) for mask in masks))
               for p in permutations(range(3)))


def families():
    first = (0, 1, 2)
    representatives = {}
    for common in range(3):
        second = first[:common] + tuple(range(3, 6 - common))
        # Fresh vertices of the third face can always be renamed consecutively.
        for third in combinations(range(9 - common), 3):
            family = (first, second, third)
            if len(set(family)) != 3:
                continue
            key = triangle_family_key(family)
            if key not in representatives:
                representatives[key] = family
    return sorted(representatives.values())


def boundary(face):
    entries = {}
    for a, b in zip(face, face[1:] + face[:1]):
        entries[tuple(sorted((a, b)))] = 1 if a < b else -1
    return entries


def determinant(rows):
    n = len(rows)
    value = 0
    for p in permutations(range(n)):
        inversions = sum(p[i] > p[j] for i, j in combinations(range(n), 2))
        monomial = (-1) ** inversions
        for i, j in enumerate(p):
            monomial *= rows[i][j]
        value += monomial
    return value


def run():
    histogram = Counter()
    bad = []
    for family in families():
        vertices = sorted(set().union(*family))
        # A nonsparse fourth column uses at least two edges of the family,
        # hence at least three of its vertices. One generic fresh vertex suffices.
        for four in combinations(vertices + [max(vertices) + 1], 4):
            for tail in permutations(four[1:]):
                if tail[0] > tail[-1]:
                    continue
                port = four[:1] + tail
                columns = [boundary(face) for face in (*family, port)]
                edges = sorted(set().union(*(set(c) for c in columns)))
                incident = [(e, tuple(c.get(e, 0) for c in columns)) for e in edges]
                incident = [(e, row) for e, row in incident if sum(map(abs, row)) >= 2]
                for selected in combinations(incident, 4):
                    matrix = [row for _, row in selected]
                    if any(sum(map(abs, c)) < 2 for c in zip(*matrix)):
                        continue
                    d = abs(determinant(matrix))
                    histogram[d] += 1
                    if d > 1:
                        bad.append(dict(family=family, port=port,
                                        edges=[e for e, _ in selected], matrix=matrix,
                                        absolute_determinant=d))
    return dict(triangle_family_classes=len(families()),
                irreducible_square_histogram=dict(sorted(histogram.items())),
                bad=bad)


if __name__ == '__main__':
    print(json.dumps(run(), indent=2))
