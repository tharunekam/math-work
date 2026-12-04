"""Exact 5-by-5 incidence ranks for concurrent, split nodal, and smooth cubics."""

from sympy import Matrix, Rational as Q


vertices = ([('A', i) for i in range(5)] + [('B', j) for j in range(5)]
            + [('C', k) for k in range(9)])
cells = [(i, j) for i in range(5) for j in range(5)]


def concurrent():
    # Dual points to x=i, y=j and x+y=k in the common chart 13X+17Y+Z=1.
    pts = {('A', i): (1, 0, -i) for i in range(5)}
    pts.update({('B', j): (0, 1, -j) for j in range(5)})
    pts.update({('C', k): (1, 1, -k) for k in range(9)})
    return {label: (Q(x, 13*x+17*y+z), Q(y, 13*x+17*y+z))
            for label, (x, y, z) in pts.items()}


def nodal(a, b, r):
    a, b, r = map(Q, (a, b, r))
    ts = {('A', i): a * r**i for i in range(5)}
    ts.update({('B', j): b * r**j for j in range(5)})
    ts.update({('C', k): 1 / (a*b*r**k) for k in range(9)})
    return {label: (t, t**2 - 1/t) for label, t in ts.items()}


def smooth(roots, generator):
    # y² = x³ + alpha*x + beta; the three nonzero 2-torsion points
    # keep the roles distinct while the common step makes the diagonals.
    e1, e2, e3 = map(Q, roots)
    assert e1 + e2 + e3 == 0 and len(set(roots)) == 3
    alpha, beta = e1*e2 + e2*e3 + e3*e1, -e1*e2*e3
    assert 4*alpha**3 + 27*beta**2 != 0
    g = tuple(map(Q, generator))

    def neg(p):
        return None if p is None else (p[0], -p[1])

    def add(p, q):
        if p is None or q is None:
            return q if p is None else p
        if q == neg(p):
            return None
        x, y = p
        u, v = q
        slope = (3*x*x + alpha)/(2*y) if p == q else (v-y)/(u-x)
        x3 = slope*slope - x - u
        return x3, slope*(x-x3) - y

    def multiple(n):
        p = None
        for _ in range(abs(n)):
            p = add(p, g)
        return neg(p) if n < 0 else p

    pts = {('A', i): add((e1, 0), multiple(i-2)) for i in range(5)}
    pts.update({('B', j): add((e2, 0), multiple(j-2)) for j in range(5)})
    pts.update({('C', k): add((e3, 0), multiple(4-k)) for k in range(9)})
    assert all(p is not None and p[1]**2 == p[0]**3 + alpha*p[0] + beta
               for p in pts.values())
    return pts


def ranks(pts):
    assert len(set(pts.values())) == len(vertices)
    rows = []
    for i, j in cells:
        e = [('A', i), ('B', j), ('C', i+j)]
        p = [pts[label] for label in e]
        assert Matrix([[x, y, 1] for x, y in p]).det() == 0
        row = [0]*(2*len(vertices))
        for s, label in enumerate(e):
            q, r = p[(s+1) % 3], p[(s+2) % 3]
            k = 2*vertices.index(label)
            row[k:k+2] = [q[1]-r[1], r[0]-q[0]]
        rows.append(row)
    jacobian = Matrix(rows)
    null = jacobian.T.nullspace()
    assert len(null) == 1 and jacobian.T*null[0] == Matrix.zeros(38, 1)
    rank = 25 - len(null)
    # Deleting a row keeps rank iff some dependence has nonzero coefficient there.
    deletions = [rank if any(v[s] != 0 for v in null) else rank-1 for s in range(25)]
    return rank, [deletions[i:i+5] for i in range(0, 25, 5)]


if __name__ == '__main__':
    examples = [('three concurrent carriers', concurrent()),
                ('nodal (3,5,2)', nodal(3, 5, 2)),
                ('nodal (5,7,3)', nodal(5, 7, 3)),
                ('smooth roots -5,0,5; G=(-4,6)', smooth((-5, 0, 5), (-4, 6))),
                ('smooth roots -4,-1,5; G=(-3,4)', smooth((-4, -1, 5), (-3, 4)))]
    for label, pts in examples:
        rank, deletions = ranks(pts)
        print(label, 'rank', rank, 'single-deletion ranks', deletions)
