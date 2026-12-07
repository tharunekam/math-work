"""Generate every primitive vertex of a closed independence cap on the full Vega16."""
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from pathlib import Path
import sys
import numpy as np

SIZE = 16
REGULAR = (1, 3, 3, 3, 3, 1, 3, 3, 7, 7, 6, 7, 7, 6, 1, 1)


def edge(u, v):
    if u > v:
        u, v = v, u
    if u == v:
        return False
    if v < 8:
        return 3 <= v-u <= 5
    if u < 8:
        return v < 14 and (v-8) % 3 == u//3
    if v < 14:
        return v-u in (1, 5)
    return (u-8) % 2 == v-14 if u < 14 else (u, v) == (14, 15)


def inverse(matrix):
    n = len(matrix)
    a = [[Fraction(t) for t in row] + [Fraction(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for j in range(n):
        p = next(i for i in range(j, n) if a[i][j])
        a[p], a[j] = a[j], a[p]
        a[j] = [x/a[j][j] for x in a[j]]
        for i in range(n):
            if i != j and a[i][j]:
                a[i] = [x-a[i][j]*t for x, t in zip(a[i], a[j])]
    assert all(a[i][j] == int(i == j) for i in range(n) for j in range(n))
    return [row[n:] for row in a]


def primitive(values):
    d = reduce(lcm, (x.denominator for x in values), 1)
    z = [int(x*d) for x in values]
    g = reduce(gcd, z, 0)
    return tuple(x//g for x in z)


def cap_simplex(numerator, denominator):
    cap = Fraction(numerator, denominator)
    a0 = Fraction(21, 62)
    assert a0 < cap < Fraction(1, 2)
    a = [[int(edge(i, j)) for j in range(SIZE)] for i in range(SIZE)]
    adj = [sum(v << j for j, v in enumerate(row)) for row in a]
    maximal = [s for s in range(1 << SIZE)
               if all((s & adj[j] == 0) == bool((s >> j) & 1) for j in range(SIZE))]
    assert len(set(adj)) == SIZE and len(maximal) == 30 and set(adj) <= set(maximal)
    assert sum(v.bit_count() for v in adj) == 82
    c = [Fraction(q, 62) for q in REGULAR]
    assert max(sum(c[j] for j in range(SIZE) if m >> j & 1) for m in maximal) == a0
    assert sum(c) == 1 and all(sum(c[j]*v for j, v in enumerate(row)) == a0 for row in a)
    inv = inverse(a)
    vertices = [primitive([cap/a0*c[j]-(cap-a0)/c[i]*inv[j][i] for j in range(SIZE)])
                for i in range(SIZE)]
    def cap_row(mask):
        return [numerator-denominator*((mask >> j) & 1) for j in range(SIZE)]
    base = [cap_row(mask) for mask in adj]
    extra = [[int(i == j) for j in range(SIZE)] for i in range(SIZE)]
    extra.extend(cap_row(m) for m in maximal if m not in adj)
    assert all(sum(v) > 0 for v in vertices)
    assert all(sum(x*y for x, y in zip(v, row)) == 0 if k != i else
               sum(x*y for x, y in zip(v, row)) > 0
               for i, v in enumerate(vertices) for k, row in enumerate(base))
    return adj, vertices, base, extra


def clip(vertices, active_rows, cuts):
    # A common face of two distinct vertices is an edge iff it has just those two vertices.
    w = np.array(vertices, dtype=np.int64)
    active_rows = list(active_rows)
    queue = list(cuts)
    while queue:
        bound = int(abs(w).max())
        row_bound = max(abs(x) for r in active_rows + queue for x in r)
        assert SIZE*bound*row_bound < 2**63
        all_dots = w @ np.array(queue, dtype=np.int64).T
        losses = (all_dots < 0).sum(axis=0)
        no_loss = np.flatnonzero(losses == 0)
        choose = int(no_loss[0] if len(no_loss) else np.argmax(losses))
        cut = queue.pop(choose)
        z = all_dots[:, choose]
        if z.min() >= 0:
            active_rows.append(cut)
            continue
        # Each crossing edge contributes one new vertex on the cut.
        if z.max() <= 0:
            w = w[z == 0]
            assert len(w)
            active_rows.append(cut)
            continue
        zeros = (w @ np.array(active_rows, dtype=np.int64).T) == 0
        active = [sum(1 << int(k) for k in np.flatnonzero(row)) for row in zeros]
        incidence = [sum(1 << int(i) for i in np.flatnonzero(col)) for col in zeros.T]
        full = (1 << len(w))-1
        accepted = {}
        out = {tuple(v) for v in w[z >= 0].tolist()}
        assert 2*bound*int(abs(z).max()) < 2**63
        for i in np.flatnonzero(z > 0).tolist():
            for j in np.flatnonzero(z < 0).tolist():
                common = active[i] & active[j]
                if common.bit_count() < SIZE-2:
                    continue
                if common not in accepted:
                    face = full
                    flags = common
                    while flags:
                        bit = flags & -flags
                        face &= incidence[bit.bit_length()-1]
                        flags -= bit
                    accepted[common] = face.bit_count() == 2
                if accepted[common]:
                    crossing = w[j]*z[i]-w[i]*z[j]
                    out.add(tuple((crossing // np.gcd.reduce(crossing)).tolist()))
        w = np.array(sorted(out), dtype=np.int64)
        active_rows.append(cut)
    return sorted(map(tuple, w.tolist()))


def generate(numerator, denominator, path, extra_cuts=()):
    adj, simplex, base, cuts = cap_simplex(numerator, denominator)
    vertices = clip(simplex, base, cuts+list(extra_cuts))
    assert all(min(v) >= 0 and sum(v) > 0 for v in vertices)
    rows = [(len(vertices), SIZE), adj, *vertices]
    Path(path).write_text(''.join(' '.join(map(str, row))+'\n' for row in rows))
    return len(vertices)


if __name__ == '__main__':
    print(generate(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]))
