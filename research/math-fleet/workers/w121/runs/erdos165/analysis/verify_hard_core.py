"""Exhaustive exact checks for the hard-core susceptibility and square stability formulas."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def masks_with_edges(n, mask):
    adj = [0] * n
    for i, (u, v) in enumerate(combinations(range(n), 2)):
        if mask >> i & 1:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def configuration_data(adj):
    n = len(adj)
    rows = {}
    for I in range(1 << n):
        blocked = 0
        for u in bits(I):
            blocked |= adj[u]
        if blocked & I:
            continue
        R = (1 << n) - 1 - (blocked | I)
        pairs = list(combinations(bits(R), 2))
        ee = sum((adj[u] >> v) & 1 for u, v in pairs)
        squares = sum((R & adj[u] & adj[v]).bit_count() ** 2
                      for u, v in pairs if not (adj[u] >> v) & 1)
        rows[I] = I.bit_count(), R.bit_count(), ee, squares, R
    for I, (_, r, _, _, R) in rows.items():
        for u, v in combinations(bits(R), 2):
            if not adj[u] >> v & 1:
                U, V = 1 << u, 1 << v
                assert r - rows[I | U][1] - rows[I | V][1] + rows[I | U | V][1] == (
                    R & adj[u] & adj[v]).bit_count()
    return rows


def equal_cliques(adj):
    return (len({N.bit_count() for N in adj}) == 1
            and all((adj[u] >> v) & 1 or not (adj[u] & adj[v])
                    for u, v in combinations(range(len(adj)), 2)))


def verify_graph(adj, rows, l):
    n = len(adj)
    i2 = comb(n, 2) - sum(N.bit_count() for N in adj) // 2
    Z = sum(l ** row[0] for row in rows.values())
    probabilities = {I: l ** row[0] / Z for I, row in rows.items()}

    def E(f):
        return sum(probabilities[I] * f(*row[:4]) for I, row in rows.items())

    mu = E(lambda k, r, e, w: k)
    mr = E(lambda k, r, e, w: r)
    ee = E(lambda k, r, e, w: e)
    var = E(lambda k, r, e, w: (k-mu)**2)
    cov = E(lambda k, r, e, w: (k-mu)*(r-mr))
    slope = cov / var
    intercept = mr - mu*slope
    noise = E(lambda k, r, e, w: (r-intercept-slope*k)**2)
    W = E(lambda k, r, e, w: w)
    assert mu == l*mr and cov == (var-mu)/l
    assert E(lambda k, r, e, w: (k-l*r)**2) == (1+l)*mu + 2*l*l*ee
    assert mu*mu/var == (1+l)*mu + l*l*(2*ee-noise)
    assert (noise == 0) == equal_cliques(adj)
    assert i2*noise >= (l/(1+l))**2 * W
    Uweighted = E(lambda k, r, e, w: (comb(k+r, 2)-e)*(r-intercept-slope*k)**2)
    assert Uweighted >= (l/(1+l))**2 * W
    if len({N.bit_count() for N in adj}) == 1 and i2:
        d = adj[0].bit_count()
        triples = Counter(row[0] for row in rows.values())
        p0, p1, p2 = (triples[k] * l**k / Z for k in range(3))
        c = [((adj[u] & adj[v]).bit_count()) for u, v in combinations(range(n), 2)
             if not (adj[u] >> v) & 1]
        bar = Q(sum(c), i2)
        cv = sum((x-bar)**2 for x in c)/i2
        assert noise >= p2*cv + bar**2/(1/p0+4/p1+1/p2)
        if all(not (adj[u] & adj[v]) for u, v in combinations(range(n), 2)
               if adj[u] >> v & 1):
            assert bar == Q(d*(d-1), n-1-d)
    def normalized_w(k, r, e, w):
        slots = comb(k+r, 2)-e
        return Q(w, slots) if slots else Q(0)

    normalized = E(normalized_w)
    assert noise >= (l/(1+l))**2 * normalized
    codeg = max(((adj[u] & adj[v]).bit_count() for u, v in combinations(range(n), 2)
                if not adj[u] >> v & 1), default=0)
    degree = max(N.bit_count() for N in adj)
    assert W <= codeg*max(0, degree-1)*ee
    # The degree sum on each edge in a triangle-free graph is at most n.
    if all(not (adj[u] & adj[v]) for u, v in combinations(range(n), 2)
           if adj[u] >> v & 1):
        for k, r, e, w, _ in rows.values():
            assert (degree+1)*(k+r) >= n
            assert (k+r-2)*normalized_w(k, r, e, w) <= 4*codeg*e
        assert (Q(n, degree+1)-2)*normalized <= 4*codeg*ee
    flow = Q(0)
    for I, (k, r, e, _, R) in rows.items():
        square_degrees = sum((adj[u] & R).bit_count()**2 for u in bits(R))
        triangles3 = sum((adj[u] & adj[v] & R).bit_count()
                         for u, v in combinations(bits(R), 2) if adj[u] >> v & 1)
        deltas = sum(e-rows[I | (1 << u)][2] for u in bits(R))
        assert deltas == square_degrees-triangles3
        flow += probabilities[I]*deltas
    q = E(lambda k, r, e, w: (k-mu)*(e-ee))
    s = E(lambda k, r, e, w: (e-ee)**2) - q*q/var
    assert E(lambda k, r, e, w: (k-l*r)*(e-ee)) == -l*flow
    assert noise*s >= (flow+mu*q/(l*var))**2
    return int(noise == 0)


def check_blowups():
    for base, pairs, alpha, coeff in [
            (2, [(0, 1)], 1, [1, 2]),
            (5, [(i, (i+1) % 5) for i in range(5)], 2, [1, 5, 5])]:
        for t in (1, 2, 5, 16):
            for l in (Q(1, 2), Q(1), Q(2)):
                a = (1+l)**t
                z = a-1
                Z = sum(m*z**k for k, m in enumerate(coeff))
                Zp = t*a/(1+l)*sum(k*m*z**(k-1) for k, m in enumerate(coeff) if k)
                mean = l*Zp/Z
                p = l/(1+l)
                assert alpha*t/mean < 1/p
                if base == 2:
                    assert alpha*t/mean == (1-Q(1, 2*a))/p
                if t <= 2:
                    adj = [0]*(base*t)
                    for u, v in pairs:
                        for x in range(u*t, (u+1)*t):
                            for y in range(v*t, (v+1)*t):
                                adj[x] |= 1 << y
                                adj[y] |= 1 << x
                    rows = configuration_data(adj)
                    direct = sum(l**k*k for k, *_ in rows.values()) / sum(
                        l**k for k, *_ in rows.values())
                    assert mean == direct


if __name__ == "__main__":
    all_graphs = triangle_free = equality = triangle_free_equality = 0
    for n in range(1, 6):
        for mask in range(1 << comb(n, 2)):
            adj = masks_with_edges(n, mask)
            tri_free = all(not (adj[u] & adj[v]) for u, v in combinations(range(n), 2)
                           if (adj[u] >> v) & 1)
            rows = configuration_data(adj)
            for l in (Q(1, 2), Q(1), Q(2)):
                eq = verify_graph(adj, rows, l)
            all_graphs += 1
            triangle_free += tri_free
            equality += eq
            triangle_free_equality += eq*tri_free
    check_blowups()
    print(f"{all_graphs} labeled graphs ({triangle_free} triangle-free), 3 exact activities each.")
    print(f"Zero-regression-error classification matched all cases: {equality} total, "
          f"{triangle_free_equality} triangle-free.")
    print("Regular low-level, global and adaptive square bounds, and sparse-codegree cap passed.")
    print("Residual-edge flow and covariance-projection bound passed.")
    print("Two blow-up formulas checked at four sizes and three activities; "
          "t=1,2 also matched direct independent-set enumeration.")
