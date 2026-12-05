#!/usr/bin/env python3
"""Exact checks of the actual-cell deficit and one-gap CDF lemmas, plus floating Gram replay."""
from fractions import Fraction as Q
import hashlib
import json
from math import cos, pi, sin
from random import Random
from pathlib import Path

SEED = 20261205
HALF = Q(1, 2)


def intervals(k, M, rng, repetitions):
    for _ in range(repetitions):
        marks = sorted(rng.sample(range(M), k))
        yield lambda i, j: (marks[(i+j) % k] - marks[i % k]) % M


def hinge(x, c, eta):
    return (max(c-x+eta, 0)**2 - max(c-x-eta, 0)**2)/(4*eta)


def cdf(x, c, eta):
    return min(2*eta, max(0, c-x+eta))/(2*eta)


def cost_replay():
    rng = Random(SEED)
    laws = probes = 0
    for k in range(2, 17):
        for M in (k, 2*k+1, 3*k*k):
            s = Q(k, M)
            eta = s/2
            for d in intervals(k, M, rng, 3):
                gaps = [s*d(i, 1) for i in range(k)]
                costs = [max(HALF-x, 0) for x in gaps]
                alpha = sum(hinge(x, HALF, eta) for x in gaps)/k
                assert sum(costs)/k <= alpha
                for j in range(1, min(k, 10)):
                    total = [sum(costs[(i+h) % k] for h in range(j)) for i in range(k)]
                    assert sum(total)/k <= j*alpha
                    for i in range(k):
                        for u in (-eta, -eta/2, 0, eta):
                            y = s*d(i, j)+u
                            assert (j-HALF)*s <= y <= j*max(gaps)+eta
                            assert Q(j, 2)-eta <= y+total[i]
                            probes += 1
                    laws += 1
    return dict(laws=laws, probes=probes)


def tail_replay():
    rng = Random(SEED)
    pairs = positive = 0
    for k in range(3, 19):
        for M in (k, 2*k+1, 3*k*k, 8*k*k):
            s = Q(k, M)
            eta = s/2
            for d in intervals(k, M, rng, 3):
                alpha = sum(hinge(s*d(i, 1), HALF, eta) for i in range(k))/k
                for j in range(1, min(10, k)):
                    A = Q(j, 2)-eta
                    for c in (Q(7, 12), Q(1, 4), A*Q(7, 8)):
                        if not 0 <= c < A:
                            continue
                        tail = sum(cdf(s*d(i, j), c, eta) for i in range(k))/k
                        shortfall = sum(hinge(s*d(i, j), c, eta) for i in range(k))/k
                        assert tail <= j*alpha/(A-c) and shortfall <= c*j*alpha/A
                        assert bool(tail) == bool(shortfall)
                        pairs += 1
                        positive += bool(tail)
    return dict(threshold_pairs=pairs, positive_tails_and_hinges=positive)


def unit_cdf(start, x):
    return min(1, max(0, x-start))


def positive_area(x, y, P, R):
    if min(P, R) >= 0:
        return (y-x)*(P+R)/2
    if max(P, R) <= 0:
        return 0
    return (y-x)*max(P, R)**2/(2*abs(P-R))


def comparison_replay():
    e = Q(1, 10000)+Q(1, 20000000)
    a, b, c = HALF+e, HALF+e+1, Q(7, 12)
    count = 0
    for n in range(1, 40):
        for m in range(1, 16):
            v, v2 = e*n/39, Q(m, 31)
            p = v/(v+v2)
            F = lambda x: p*unit_cdf(HALF-v2, x)+(1-p)*unit_cdf(HALF+v, x)
            D = lambda x: F(x)-unit_cdf(a, x)
            D0 = lambda x: F(x)-unit_cdf(HALF, x)
            edges = sorted({Q(0), HALF-v2, HALF+v, HALF-v2+1, HALF+v+1, a, b, HALF, HALF+1, c})
            cells = list(zip(edges, edges[1:]))
            alpha = sum((y-x)*(F(x)+F(y))/2 for x, y in cells if y <= HALF)
            area = sum((y-x)*(D(x)+D(y))/2 for x, y in cells)
            pos = sum(positive_area(x, y, D0(x), D0(y)) for x, y in cells)
            assert all(D(x) >= 0 for x in edges) and area == e and 0 <= alpha <= e
            assert D(c) <= (e-alpha)/(c-a) and pos <= e and D0(c) <= (e-alpha)/(c-a)-e
            count += 1
    return dict(unit_mass_unit_mean_laws=count)


def gram_replay():
    rng = Random(SEED)
    w = [2, 5, 7, 8, 9, 9, 8, 7, 5, 2]
    scores = joins = 0
    residual_bound = 2e-9
    for k in (10, 11, 13, 16, 30):
        for M in (k, k+1, 2*k+3, 3*k*k):
            s = k/M
            for d in intervals(k, M, rng, 5):
                for i in range(k):
                    for a in range(10):
                        for b in range(10-a):
                            assert d(i, a+b) == d(i, a)+d(i+a, b)
                            joins += 1
                for t in (0, pi/3, pi, 3*pi, 2*pi/s):
                    B = t*s/2
                    if B > pi+1e-10:
                        continue
                    angle = lambda i, h: t*(s*d(i, h)-h)
                    c = [sum(cos(angle(i, h)) for i in range(k))/k for h in range(10)]
                    gram = sum(sum(w[h]*cos(angle(i, h)) for h in range(10))**2 +
                               sum(w[h]*sin(angle(i, h)) for h in range(10))**2 for i in range(k))/k
                    score = sum(w[a]*w[b]*c[abs(a-b)] for a in range(10) for b in range(10))
                    damp = 1 if B == 0 else sin(B)/B
                    smooth = 446+2*sum(sum(x*y for x, y in zip(w, w[h:]))*damp*c[h] for h in range(1, 10))
                    assert abs(gram-score) < residual_bound
                    assert abs(smooth-(446*(1-damp)+damp*gram)) < residual_bound and smooth > -residual_bound
                    scores += 1
    return dict(exact_cocycle_joins=joins, floating_scores=scores, residual_bound=residual_bound)


if __name__ == "__main__":
    out = dict(seed=SEED, source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               cost=cost_replay(), tails=tail_replay(), comparison=comparison_replay(), gram=gram_replay())
    print(json.dumps(out, indent=2, sort_keys=True))
