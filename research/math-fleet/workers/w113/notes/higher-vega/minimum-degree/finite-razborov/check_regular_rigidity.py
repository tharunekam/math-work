"""Certify uniqueness of the physical regular weighting, using only Python integers.

Run python3 check_regular_rigidity.py. The reduction proof giving the affine
dependence on i is in Regular-exact-every-index.md.
"""
import json


def adjacency(i, u, v):
    ground = 3 * i - 1
    if u > v:
        u, v = v, u
    if v < ground:
        return i <= v - u <= 2 * i - 1
    if u < ground:
        return v < ground + 6 and (v - ground) % 3 == u // i
    if v < ground + 6:
        return v - u in (1, 5)
    if u < ground + 6:
        return (u - ground) % 2 == v - ground - 6
    return u != v


def compressed_matrix(i, c, p):
    ground = 3 * i - 1
    vertices = [j for j in range(ground + 8)
                if not (c and j == 2 * i - 1)
                and not (p and j == ground + 7)]
    extra = i - 1 if c else 2 * i - 1

    def column(vertex):
        if vertex >= ground:
            return 3 + vertex - ground
        if vertex == 0:
            return 1
        if vertex == extra:
            return 2
        return 0

    representatives = [0, i, 2 * i] + list(range(ground, ground + 8 - p))
    result = []
    for vertex in representatives:
        row = [0] * (11 - p)
        for neighbor in vertices:
            if adjacency(i, vertex, neighbor):
                row[column(neighbor)] += 1
        result.append(row)
    return result


def determinant(matrix):
    """Fraction-free elimination, with exact division at each step."""
    a = [row[:] for row in matrix]
    n = len(a)
    sign = 1
    previous = 1
    for k in range(n - 1):
        pivot = next((j for j in range(k, n) if a[j][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for row in range(k + 1, n):
            for col in range(k + 1, n):
                numerator = a[row][col] * a[k][k] - a[row][k] * a[k][col]
                quotient, remainder = divmod(numerator, previous)
                assert remainder == 0
                a[row][col] = quotient
        previous = a[k][k]
    return sign * a[-1][-1]


def main():
    cases = []
    for c in range(2):
        for p in range(2):
            base = compressed_matrix(2, c, p)
            adjacent = compressed_matrix(3, c, p)
            d2, d3 = determinant(base), determinant(adjacent)
            assert (d2, d3) == ((1 - 2*c)*(12-c-p), (1 - 2*c)*(21-c-p))
            # Twelve independent physical constructions exercise the compression.
            for i in (2, 3, 4, 5, 7, 9, 12, 13, 19, 25, 31, 63):
                current = compressed_matrix(i, c, p)
                predicted = [[v + (i-2)*int(row < 9 and col == 0)
                              for col, v in enumerate(r)]
                             for row, r in enumerate(base)]
                assert current == predicted
                assert determinant(current) == (1 - 2*c)*(9*i-6-c-p)
            cases.append(dict(c=c, p=p, matrix_i2=base, determinant_i2=d2,
                              determinant_i3=d3, slope=d3-d2))
    print(json.dumps(dict(schema=1, cases=cases), indent=2))


if __name__ == "__main__":
    main()
