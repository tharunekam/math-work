# An actual rank-thirteen triangle-edge column lattice with no intrinsic basis of triangles

Use the indicated edge and triangle labels on vertices 0,…,9. Each listed simplex is oriented by increasing vertex order.

| Selected edge rows | Selected triangle columns |
|---|---|
| 01, 12, 02, 04, 15, 26, 34, 35, 36, 47, 78, 89, 39 | 012, 014, 125, 026, 034, 135, 236, 345, 346, 347, 478, 789, 389, 349 |

Here a string such as 026 denotes the three-element set {0,2,6}. With exactly these row and column orders the alternating signed maximal minors, using sign (−1)^j for the zero-based deleted column, are

    [2,−2,−2,2,2,2,2,2,2,−3,3,−3,3,−3].

The first nine rows and nine columns have determinant −3. This nine-square comprises the full triangle 012 and eight two-edge paths: oriented cyclically on 012, the three contributing triangle edges are consistently transported through the corresponding private arms to the shared node 3. The signed graph on its nine rows formed by the eight two-edge columns is a tree; quotient by its unit pivots gives the coefficient three. This also supplies a minimal-order odd-prime triangle-edge minor, since the only all-grade order-eight ternary core is the seven-vertex tetrahedron-versus-triangle restriction, and the all-grade order-seven bound excludes odd primes. For the full example attach the chordless five-cycle 3,4,7,8,9 along edge 34 and include all five consecutive-triple columns. Its signed cycle has determinant two. The glued facet incidence differs between blocks only at the physical row 34.

The displayed cofactor vector gives a primitive relation and the full rank is thirteen. Every actual thirteen-column choice omits exactly one and has index two or three, while the gcd of all maximal physical determinants is one. Thus the intrinsic column lattice is all of ℤ¹³ but it has no basis consisting of selected triangle columns. This applies to unrestricted masks. Supplying a genuine integrally exact successive higher differential would contradict the positive exact-rank theorem.

The following self-contained integer replay also verifies the physical cofactors. It requires Python 3.

```python
edges = '01 12 02 04 15 26 34 35 36 47 78 89 39'.split()
tops = '012 014 125 026 034 135 236 345 346 347 478 789 389 349'.split()

def incidence(e, t):
    if not set(e) <= set(t):
        return 0
    v, = set(t) - set(e)
    return (-1)**t.index(v)

def determinant(mat):
    a = [row[:] for row in mat]
    sign = prev = 1
    for i in range(len(a)-1):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign = -sign
        p = a[i][i]
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                a[j][k], rem = divmod(p*a[j][k] - a[j][i]*a[i][k], prev)
                assert rem == 0
        prev = p
    return sign*a[-1][-1]

matrix = [[incidence(e,t) for t in tops] for e in edges]
assert determinant([row[:9] for row in matrix[:9]]) == -3
cof = [(-1)**j * determinant([row[:j]+row[j+1:] for row in matrix])
       for j in range(len(tops))]
assert cof == [2,-2,-2,2,2,2,2,2,2,-3,3,-3,3,-3]
assert all(sum(a*b for a,b in zip(row,cof)) == 0 for row in matrix)
```

This combines the earlier W112 coprime glued-block strategy with an actual triangle-edge order-nine ternary block. Rank twelve in this restricted grade requires the separate circuit or prime-minor analysis.
