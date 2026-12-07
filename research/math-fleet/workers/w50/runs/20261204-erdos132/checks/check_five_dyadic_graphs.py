"""Replay the five-site marked graph classification and the four-site dyadic witness."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
import json


def determinant(matrix):
    total = 0
    for p in permutations(range(len(matrix))):
        inversions = sum(a > b for a, b in combinations(p, 2))
        term = (-1) ** inversions
        for i, j in enumerate(p):
            term *= matrix[i][j]
        total += term
    return total


def graph_census():
    vertices = range(5)
    pairs = list(combinations(vertices, 2))
    triangles = list(combinations(vertices, 3))
    counts = Counter()
    for mask in range(1 << len(pairs)):
        edge = [[0] * 5 for _ in vertices]
        for bit, (i, j) in enumerate(pairs):
            edge[i][j] = edge[j][i] = (mask >> bit) & 1
        marked, unmarked = 0, 0
        for tri in triangles:
            a, b, c = tri
            colour = edge[a][b]
            if colour != edge[a][c] or colour != edge[b][c]:
                continue
            if colour:
                marked += 1
            else:
                unmarked += 1
            outs = set(vertices) - set(tri)
            spokes = [{i for i in tri if edge[i][v] == colour} for v in outs]
            if any(len(S) != 1 for S in spokes) or not set(tri) - set.union(*spokes):
                break
        else:
            if marked or unmarked > 1:
                continue
            matrix = [[edge[0][i] + edge[0][j] - edge[i][j] for j in range(1,5)]
                      for i in range(1,5)]
            degree = tuple(sorted(map(sum, edge)))
            counts[degree, determinant(matrix)] += 1
    expected = {((1,1,2,2,2), 1): 60, ((2,2,2,2,2), 5): 12}
    assert dict(counts) == expected, counts
    return [{"marked_degrees": list(degree), "determinant": det, "mod_3": det % 3,
             "labelled_colourings": number} for (degree, det), number in sorted(counts.items())]


def sharp_witness():
    u, v = Fraction(9, 41), Fraction(40, 41)
    assert u*u + v*v == 1
    s = Fraction(5,4) - u
    assert 1 < s < Fraction(3,2)
    points = [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)),
              (Fraction(1,4), Fraction(0)), (u/2, v/2)]
    squares = [sum((a-b)**2 for a,b in zip(left,right))
               for left,right in combinations(points,2)]
    assert squares == [1,Fraction(1,16),Fraction(1,4),Fraction(9,16),s,s/4]
    assert len(set(squares)) == 6
    return {"u": str(u), "v": str(v), "s": str(s), "squares": list(map(str,squares))}


if __name__ == "__main__":
    print(json.dumps({"graphs_examined": 1024, "accepted": graph_census(),
                      "four_site_exact_rational_test": sharp_witness()}, indent=2))
