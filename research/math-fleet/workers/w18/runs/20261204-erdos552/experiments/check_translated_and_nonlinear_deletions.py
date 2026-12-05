import json, random
from collections import Counter


def field(q, poly):
    m = q.bit_length() - 1
    def mul(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= poly
        return c
    T = [[mul(a, b) for b in range(q)] for a in range(q)]
    assert all(len(set(T[a])) == q for a in range(1, q))
    inv = [0] + [T[a].index(1) for a in range(1, q)]
    def direction(v):
        x, y = v >> m, v & (q - 1)
        return T[y][inv[x]] if x else q
    def det(u, v):
        return T[u >> m][v & (q - 1)] ^ T[u & (q - 1)][v >> m]
    L = [[] for _ in range(q + 1)]
    for v in range(1, q*q):
        L[direction(v)].append(v)
    return T, det, L


def subspaces(q, exhaustive, rng):
    if exhaustive:
        layer = {frozenset([0])}
        for k in range(q.bit_length()):
            yield from sorted(layer, key=lambda W: tuple(sorted(W)))
            if 2**k == q:
                break
            layer = {W | frozenset(x ^ v for x in W) for W in layer
                     for v in range(1, q*q) if v not in W}
    else:
        seen = {frozenset([0])}
        for k in range(1, q.bit_length()):
            for _ in range(50):
                W = {0}
                while len(W) < 2**k:
                    v = rng.randrange(1, q*q)
                    if v not in W:
                        W |= {x ^ v for x in W}
                seen.add(frozenset(W))
        yield from sorted(seen, key=lambda W: (len(W), tuple(sorted(W))))


def incidence(q, B, det, L):
    b = [sum(v in B for v in line) for line in L]
    M = []
    internal = 0
    for line in L:
        mx = 0
        for v in line:
            loss = sum(det(v, x) == 1 for x in B)
            if v in B:
                internal += loss
            else:
                mx = max(mx, loss)
        M.append(mx)
    assert internal % 2 == 0
    return b, M, internal // 2


def feasible(q, B, data):
    b, M, eB = data
    for C in (1, 2, 3, 4):
        for t in (0, 1):
            a = q + 2 - len(B) - t
            if not 0 <= a <= q+1 or (not t and a > C+1):
                continue
            can_del = [v <= C for v in M]
            can_keep = [M[i] <= C+1 and b[i]+t <= C for i in range(q+1)]
            if any(not (d or k) for d, k in zip(can_del, can_keep)):
                continue
            mandatory = [i for i in range(q+1) if not can_keep[i]]
            optional = [i for i in range(q+1) if can_del[i] and can_keep[i]]
            if not len(mandatory) <= a <= len(mandatory)+len(optional):
                continue
            A = mandatory + sorted(optional, key=lambda i: (-b[i], i))[:a-len(mandatory)]
            assert len(A) == a
            assert all(M[i]+(i in A) <= C+1 for i in range(q+1))
            assert all(b[i]+t <= C for i in range(q+1) if i not in A)
            surplus = (1+t)*a + sum(b[i] for i in A) + eB - 2*(q+1)
            yield C, t, surplus


def translated(q, poly, exhaustive):
    _, det, L = field(q, poly)
    rng = random.Random(8900+q)
    c = Counter()
    max_surplus = {}
    for W in subspaces(q, exhaustive, rng):
        c['subspaces'] += 1
        r = [1+sum(v in W for v in line) for line in L]
        if exhaustive:
            seen = set(W)
            shifts = []
            for v in range(1, q*q):
                if v not in seen:
                    shifts.append(v)
                    seen.update(x ^ v for x in W)
        else:
            shifts = sorted({min(x ^ v for x in W) for v in
                             (rng.randrange(1, q*q) for _ in range(3))} - {0})
        for shift in shifts:
            B = frozenset(x ^ shift for x in W)
            assert 0 not in B
            c['cosets'] += 1
            b, M, eB = incidence(q, B, det, L)
            assert all(bi in (0, ri) for bi, ri in zip(b, r))
            for C, t, surplus in feasible(q, B, (b, M, eB)):
                c['feasible_instances'] += 1
                heavy = [i for i in range(q+1) if r[i] > C+1]
                assert len(heavy) <= 1 and all(r[i]**2 >= len(B) and b[i] for i in heavy)
                assert 2*eB <= (C+2)*len(B) and 2*surplus <= (C+2)*q
                max_surplus[str(C)] = max(max_surplus.get(str(C), -10**20), surplus)
                if C == 1:
                    c['loss_one_instances'] += 1
                    represented_heavy = [i for i in range(q+1) if b[i] >= 2]
                    assert len(represented_heavy) <= 1 and eB < len(B) and surplus < 0
    return dict(q=q, exhaustive=exhaustive, counts=dict(sorted(c.items())), max_surplus=max_surplus)


def nonlinear(q, poly, s):
    T, det, L = field(q, poly)
    rng = random.Random(9900+q)
    def power(x, n):
        result = 1
        for _ in range(n):
            result = T[result][x]
        return result
    K = [x for x in range(q) if power(x, s) == x]
    assert len(K) == s
    m = q.bit_length()-1
    U = frozenset((x << m)|y for x in K for y in K if x or y)
    assert all(sum(det(v, x)==1 for x in U)==s for v in U)
    samples = {U, frozenset()}
    for b in range(len(U)+1):
        for _ in range(3):
            samples.add(frozenset(rng.sample(sorted(U), b)))
    counts = Counter()
    max_feasible = {}
    for B in sorted(samples, key=lambda B: (len(B), tuple(sorted(B)))):
        counts['subsets'] += 1
        data = incidence(q, B, det, L)
        for C, t, surplus in feasible(q, B, data):
            counts['feasible_instances'] += 1
            max_feasible[str(C)] = max(max_feasible.get(str(C), 0), len(B))
            if s >= C+3:
                counts['nontrivial_bound_instances'] += 1
                assert B != U
                assert len(B) <= s*s-2-(s-C-1)*(s-C-2)
                assert all(sum(det(v, x)==1 for x in U-B) >= s-C-1 for v in U-B)
    return dict(q=q, s=s, counts=dict(sorted(counts.items())), max_feasible=max_feasible)


if __name__ == '__main__':
    print(json.dumps(dict(translated=[translated(4,7,True), translated(8,11,True),
                                     translated(16,19,False), translated(64,67,False)],
                          nonlinear=[nonlinear(16,19,4), nonlinear(64,67,8)]),
                     sort_keys=True, indent=2))
