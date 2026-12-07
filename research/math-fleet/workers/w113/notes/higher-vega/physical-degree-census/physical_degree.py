"""Reconstruct an occupied-support minimum-degree polytope with exact integer coordinates."""
from fractions import Fraction
from functools import reduce
from math import gcd
import numpy as np


def edge(i, j):
    if i > j:
        i, j = j, i
    if i == j:
        return False
    if j < 8:
        return 3 <= j-i <= 5
    if i < 8:
        return j < 14 and (j-8) % 3 == i//3
    if j < 14:
        return j-i in (1, 5)
    return (i-8) % 2 == j-14 if i < 14 else (i, j) == (14, 15)


def graph(mask):
    sites = [i for i in range(16) if mask >> i & 1]
    return [sum(int(edge(u, v)) << j for j, v in enumerate(sites)) for u in sites]


def capacities(mask, numerator, denominator, independence=None):
    adj = graph(mask)
    n = len(adj)
    base = [[int(i == j) for j in range(n)] for i in range(n)]
    pending = [[denominator*((adj[i] >> j) & 1)-numerator for j in range(n)] for i in range(n)]
    if independence is not None:
        a,b = independence
        maximal = [u for u in range(1 << n) if all(bool(u >> i & 1) == (not (u & adj[i])) for i in range(n))]
        pending.extend([a-b*((u >> i) & 1) for i in range(n)] for u in maximal)
    return intersect(base, base, pending)


def intersect(initial, base, pending):
    n = len(initial[0])
    base = list(base)
    pending = list(pending)
    w = np.array(initial, dtype=np.int64)
    while pending and len(w):
        bound = int(w.max())
        rb = max(abs(z) for row in base+pending for z in row)
        assert n*bound*rb < 2**63
        candidates = w @ np.asarray(pending, dtype=np.int64).T
        losses = (candidates < 0).sum(0)
        redundant = np.flatnonzero(losses == 0)
        pick = int(redundant[0] if len(redundant) else np.argmax(losses))
        cut = pending.pop(pick)
        z = candidates[:, pick]
        if z.min() >= 0:
            base.append(cut)
            continue
        if z.max() <= 0:
            w = w[z == 0]
            base.append(cut)
            continue
        zero = (w @ np.asarray(base, dtype=np.int64).T) == 0
        rows = [sum(1 << int(k) for k in np.flatnonzero(row)) for row in zero]
        incidence = [sum(1 << int(i) for i in np.flatnonzero(col)) for col in zero.T]
        full = (1 << len(w))-1
        decision = {}
        result = set(map(tuple, w[z >= 0].tolist()))
        safe_cross = 2*bound*int(abs(z).max()) < 2**63
        for i in np.flatnonzero(z > 0).tolist():
            for j in np.flatnonzero(z < 0).tolist():
                flags = rows[i] & rows[j]
                if flags.bit_count() < n-2:
                    continue
                if flags not in decision:
                    f, face = flags, full
                    while f:
                        bit = f & -f
                        face &= incidence[bit.bit_length()-1]
                        f -= bit
                    decision[flags] = face.bit_count() == 2
                if decision[flags]:
                    if safe_cross:
                        a = w[j]*z[i]-w[i]*z[j]
                        v = tuple((a//np.gcd.reduce(a)).tolist())
                    else:
                        a = [int(y)*int(z[i])-int(x)*int(z[j]) for x,y in zip(w[i],w[j])]
                        g = reduce(gcd, a, 0)
                        v = tuple(x//g for x in a)
                    result.add(v)
        w = np.array(sorted(result), dtype=np.int64)
        base.append(cut)
    return sorted(map(tuple, w.tolist()))


def degree_prism(mask):
    adj = graph(mask)
    k = len(adj)
    u = [[int(i == j) for j in range(k)] for i in range(k)]
    initial = [[d*x for x in row]+[p] for row in u for p,d in [(333,1000),(1,3)]]
    base = [row+[0] for row in u]+[[-333]*k+[1000],[1]*k+[-3]]
    cuts = [[(row >> j) & 1 for j in range(k)]+[-1] for row in adj]
    return intersect(initial,base,cuts)


def distance_constants(vertices, prism):
    # For normalized w and old v, TV(w,v)/(1/3-t) equals
    # 3 sum |w_j S_v - v_j S_w| / (2 S_v (S_w-3z)).
    if not vertices:
        assert not prism
        return Fraction(0)
    reference = [(v,sum(v)) for v in vertices]
    old = set(vertices)
    worst = Fraction(0)
    for row in prism:
        w, z = row[:-1], row[-1]
        s = sum(w)
        assert 1000*z >= 333*s and 3*z <= s
        if 3*z == s:
            g = reduce(gcd, w, 0)
            assert tuple(x//g for x in w) in old
            continue
        best = None
        for v, total in reference:
            value = Fraction(3*sum(abs(x*total-y*s) for x,y in zip(w,v)), 2*total*(s-3*z))
            if best is None or value < best:
                best = value
        worst = max(worst, best)
    return worst


def physical_bound(vertices, adjacency, rules, squares):
    # Each y is twice the selected half before division by the primitive mass.
    n = len(vertices)
    masses = list(map(sum, vertices))
    entries = [[0]*(i+1) for i in range(n)]
    total = sum(t for t, _ in rules)
    for tickets, order in rules:
        assert tickets > 0 and sorted(order) == list(range(len(adjacency)))
        selections, neighbors = [], []
        for w, mass in zip(vertices, masses):
            y = [0]*len(w)
            remaining = mass
            for site in order:
                y[site] = min(remaining, 2*w[site])
                remaining -= y[site]
            assert not remaining and all(0 <= x <= 2*v for x, v in zip(y,w)) and sum(y) == mass
            selections.append(y)
            neighbors.append([sum(x for k,x in enumerate(y) if mask >> k & 1) for mask in adjacency])
        for i in range(n):
            for j in range(i+1):
                entries[i][j] += tickets*sum(x*z for x,z in zip(selections[i],neighbors[j]))
    corrected = [[Fraction(25*e, 4*total*masses[i]*masses[j]) for j,e in enumerate(row)]
                 for i,row in enumerate(entries)]
    for scale, vector in squares:
        c = Fraction(scale)
        assert c >= 0 and len(vector) == n and all(type(x) == int for x in vector)
        for i in range(n):
            for j in range(i+1):
                corrected[i][j] += c*vector[i]*vector[j]
    return max(max(row) for row in corrected)
