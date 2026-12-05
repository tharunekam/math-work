"""Exact relative simplex transfer counterexample using the six-vertex projective plane."""
from itertools import combinations
from collections import Counter


def all_faces(vertices, size):
    return [frozenset(face) for face in combinations(vertices, size)]


def entry(lower, upper):
    if len(upper) != len(lower) + 1 or not lower <= upper:
        return 0
    vertex, = upper - lower
    return (-1) ** sum(t < vertex for t in upper)


def minor_det(rows):
    a = [r[:] for r in rows]
    n = len(a)
    sign, previous = 1, 1
    for j in range(n - 1):
        i = next((i for i in range(j, n) if a[i][j]), None)
        if i is None:
            return 0
        if i != j:
            a[j], a[i] = a[i], a[j]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                value = pivot*a[i][k] - a[i][j]*a[j][k]
                assert value % previous == 0
                a[i][k] = value // previous
        previous = pivot
    return sign*a[-1][-1]


def key(face):
    return ''.join(str(x) for x in sorted(face))


def geometry(proper):
    vertices = list(range(10 if proper else 7))
    apex = vertices[-1]
    old_rows = all_faces(range(6), 2)
    old_cols = [frozenset(map(int, text)) for text in
                '012 023 034 045 015 245 135 124 235 134'.split()]
    interface = old_rows[:]
    private_left, private_right = set(), set()
    if proper:
        marker = frozenset({0, 6})
        interface.append(marker)
        private_left = {frozenset({6, 7})}
        private_right = {frozenset({1, 8})}
    gens = set(interface) | private_left | private_right
    assert all(apex not in r for r in gens)

    def retained(face):
        return any(r <= face for r in gens)

    faces = [[s for s in all_faces(vertices, k) if retained(s)] for k in range(len(vertices)+1)]

    def bd(s):
        return [(s-{v}, entry(s-{v}, s)) for v in s if retained(s-{v})]

    def cone(s):
        return [] if apex in s else [(s|{apex}, entry(s, s|{apex}))]

    for grade in faces:
        for s in grade:
            coeff = Counter()
            for d, h in [(bd, cone), (cone, bd)]:
                for t, c in d(s):
                    for u, b in h(t):
                        coeff[u] += b*c
            assert {u:c for u,c in coeff.items() if c} == {s:1}

    left = set(old_cols) | {s for s in faces[3] if any(r<=s for r in private_left)}
    right = set(faces[3]) - left
    assert all(not any(r<=s for r in private_left) for s in right)
    assert all(not any(r<=s for r in private_right) for s in left)
    assert all(any(r<=s for s in left) and any(r<=s for s in right) for r in interface)
    assert all(r|{apex} in right for r in interface)
    if proper:
        # The whole row graph is connected and has exactly two isolated private vertices
        # after the marked rows are removed.
        seen = {interface[0]}
        while True:
            added = {s for r in seen for s in gens if r!=s and len(r|s)==3}
            if added<=seen:
                break
            seen |= added
        assert seen == gens
        assert len(next(iter(private_left)) | next(iter(private_right))) == 4

    def transfer(r, h):
        return sum(entry(r,c)*entry(c,h) for c in left)

    # Old-row projection of every true next-coface transfer factors integrally
    # through the projective-plane boundary, including old cofaces without the apex.
    for r in old_rows:
        for h in faces[4]:
            assert transfer(r,h) == sum(entry(r,c)*entry(c,h) for c in old_cols)

    # The higher columns c+apex each physically recover an old generator, up to orientation.
    for c in old_cols:
        for r in old_rows:
            assert entry(c,c|{apex})*transfer(r,c|{apex}) == entry(r,c)
    if proper:
        u = next(iter(private_left))
        h = u|marker|{apex}
        assert len(h)==4 and all(transfer(r,h)==0 for r in old_rows)
        assert abs(transfer(marker,h)) == 1
        # Every c+apex higher column has zero extra interface coordinate.
        assert all(transfer(marker, c|{apex})==0 for c in old_cols)

    A = [[entry(r,c) for c in old_cols] for r in old_rows]
    assert all(sum(row) % 2 == 0 for row in A)
    frequencies = Counter()
    first = None
    for sel in combinations(range(15),10):
        square = [A[i] for i in sel]
        det = minor_det(square)
        frequencies[det] += 1
        if det and first is None:
            first = sel
    print('proper',proper,'relative ranks',list(map(len,faces)),
          'left/right middle',len(left),len(right),
          'projected physical minors',sorted(frequencies.items()))
    assert first and set(frequencies) == {-2,0,2}
    if not proper:
        print('rows',[key(old_rows[i]) for i in first])
        print('triangles',[key(c) for c in old_cols])
        print('higher cofaces',[key(c|{apex}) for c in old_cols])
        physical = [[transfer(old_rows[i],c|{apex}) for c in old_cols] for i in first]
        for row in physical:
            print(*row)
        print('literal rank-ten minor',minor_det(physical))
        assert abs(minor_det(physical))==2


if __name__ == '__main__':
    geometry(False)
    geometry(True)
