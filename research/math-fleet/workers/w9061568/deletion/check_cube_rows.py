"""Check the rational five-row arrangement by exact projective coordinates."""
from collections import Counter
from itertools import combinations, product
from math import gcd


MATRIX = (
    (29492, 451141, -41556, -255344, 228793, 490746),
    (-207463, -308095, -138391, 329896, -62993, -179071),
    (-280023, 30536, 198138, -171060, -200674, -197630),
)


def normalize(vector):
    divisor = gcd(*vector)
    assert divisor, "zero homogeneous vector"
    if next(value for value in vector if value) < 0:
        divisor = -divisor
    return tuple(value // divisor for value in vector)


def project(vector):
    return normalize(tuple(sum(a*b for a, b in zip(row, vector, strict=True))
                           for row in MATRIX))


def join(p, q):
    a, b, c = p
    u, v, w = q
    return normalize((b*w - c*v, c*u - a*w, a*v - b*u))


def main():
    digits = list(product(range(3), repeat=5))
    carriers = {b: project((1, *b)) for b in digits}
    centers = [project((0, *(int(i == j) for j in range(5)))) for i in range(5)]
    points = list(carriers.values()) + centers
    assert len(set(points)) == len(points) == 248

    line_pairs = Counter(join(a, b) for a, b in combinations(points, 2))
    # Pair counts 1, 3 and 6 correspond to 2, 3 and 4 points per line.
    assert Counter(line_pairs.values()) == {1: 25090, 3: 1036, 6: 405}
    for a, b, c in combinations(centers, 3):
        assert join(a, b) != join(a, c)

    all_marks = set()
    for center in centers:
        classes = [Counter(join(center, p) for b, p in carriers.items()
                           if sum(b) % 3 == color) for color in range(3)]
        assert classes[0] == classes[1] == classes[2]
        assert len(classes[0]) == 81 and set(classes[0].values()) == {1}
        row_marks = set(classes[0])
        assert all(line_pairs[line] == 6 for line in row_marks)
        assert all_marks.isdisjoint(row_marks)
        all_marks.update(row_marks)
    assert len(all_marks) == 405
    print("248 points; 25090 double, 1036 triple, 405 quadruple lines")
    print("5 nonconcurrent dual rows; 81 columns; 162 fully reused secondaries")


if __name__ == "__main__":
    main()
