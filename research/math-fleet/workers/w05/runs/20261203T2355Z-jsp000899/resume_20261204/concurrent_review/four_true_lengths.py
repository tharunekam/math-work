"""Rational squared ratios possible in a two-distance planar quadruple."""
from itertools import combinations
from sympy import Matrix, Poly, QQ, symbols

x = symbols("x")
edges = list(combinations(range(4), 2))
factors = set()
for mask in range(1, (1 << 6) - 1):
    distance = [[0] * 4 for _ in range(4)]
    for index, (a, b) in enumerate(edges):
        distance[a][b] = distance[b][a] = x if mask & (1 << index) else 1
    gram = Matrix([
        [distance[0][i] + distance[0][j] - distance[i][j] for j in range(1, 4)]
        for i in range(1, 4)
    ])
    determinant = Poly(gram.det(), x, domain=QQ)
    assert determinant
    factors.update(f.monic().as_expr() for f, _ in determinant.factor_list()[1])
expected = {x, x + 1, x - QQ(1, 2), x - QQ(1, 3), x - 2, x - 3,
            x**2 - 3*x + 1, x**2 - 4*x + 1}
assert factors == expected
print("62 labeled masks; distinct monic determinant factors:",
      ", ".join(sorted(map(str, factors))))
