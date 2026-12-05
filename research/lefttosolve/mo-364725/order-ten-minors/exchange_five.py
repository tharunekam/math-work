"""Verify both actual simplex exchanges around every order-twelve index-five witness."""
import sys
from itertools import combinations


def incidence(edge, triangle):
    if edge & triangle != edge:
        return 0
    removed = triangle ^ edge
    return (-1) ** (edge & (removed - 1)).bit_count()


def determinant(rows, columns):
    a = [[incidence(e, t) for t in columns] for e in rows]
    n = len(rows)
    previous = 1
    for j in range(n - 1):
        i = next((k for k in range(j, n) if a[k][j]), None)
        if i is None:
            return 0
        a[j], a[i] = a[i], a[j]
        pivot = a[j][j]
        for k in range(j + 1, n):
            for l in range(j + 1, n):
                a[k][l], remainder = divmod(a[k][l] * pivot - a[k][j] * a[j][l], previous)
                assert not remainder
        previous = pivot
    return abs(a[-1][-1])


def faces(ground, size):
    return [sum(1 << v for v in face) for face in combinations(range(ground), size)]


def count_exchanges(rows, columns, ground, swap_columns):
    old = columns if swap_columns else rows
    eligible = set(faces(ground, 3 if swap_columns else 2)) - set(old)
    units = 0
    inside = 0
    for new in eligible:
        values = []
        for i in range(len(old)):
            replacement = old[:i] + [new] + old[i + 1:]
            values.append(determinant(rows, replacement) if swap_columns
                          else determinant(replacement, columns))
        if 1 in values:
            units += 1
        else:
            assert all(a % 5 == 0 for a in values), (new, values)
            inside += 1
    return units, inside


if __name__ == "__main__":
    ground = int(sys.argv[1])
    witnesses = []
    lines = sys.stdin.read().splitlines()
    for line in lines:
        tokens = line.split()
        if tokens[:1] != ["exception"]:
            continue
        assert tokens[:3] == ["exception", "5", "rows"]
        split = tokens.index("columns")
        edges = list(map(int, tokens[3:split]))
        triangles = list(map(int, tokens[split + 1:]))
        assert len(edges) == len(triangles) == 12 and determinant(edges, triangles) == 5
        witnesses.append((edges, triangles))
    assert len(witnesses) == 4 and lines[-1] == "exceptions 4"
    for e, t in witnesses:
        assert all(x < 1 << ground for x in e + t)
        print("column unit/inside", count_exchanges(e, t, ground, True),
              "row unit/inside", count_exchanges(e, t, ground, False))
