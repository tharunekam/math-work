"""Check the extrema of the 14-hyperoval section moments using exact rational arithmetic."""
from fractions import Fraction
from itertools import combinations
from math import comb

# The four binomial coefficient polynomials form a basis, so all four-column
# submatrices are invertible at distinct integer abscissas.
moments = [1320, 260 * 14, 48 * comb(14, 2), 8 * comb(14, 3)]
vertices = []
for support in combinations(range(7), 4):
    matrix = [[Fraction(comb(j,r)) for j in support] + [Fraction(b)]
              for r,b in enumerate(moments)]
    for i in range(4):
        pivot = next(k for k in range(i,4) if matrix[k][i])
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        factor = matrix[i][i]
        matrix[i] = [entry / factor for entry in matrix[i]]
        for k in range(4):
            if k != i:
                factor = matrix[k][i]
                matrix[k] = [a - factor*b for a,b in zip(matrix[k],matrix[i])]
    solution = [row[-1] for row in matrix]
    if min(solution) >= 0:
        vector = [Fraction(0) for _ in range(7)]
        for j,v in zip(support,solution):
            vector[j] = v
        vertices.append(vector)
# A vertex of a nonempty bounded x>=0, Ax=b polytope has at most rank(A)
# positive entries, so this finite enumeration covers all minima.
assert min(sum(v[4:]) for v in vertices) == Fraction(1456,15)
assert min(sum(v[5:]) for v in vertices) == Fraction(136,5)
print('minimum mass at intersections 4..6 = 1456/15 and at 5..6 = 136/5')
