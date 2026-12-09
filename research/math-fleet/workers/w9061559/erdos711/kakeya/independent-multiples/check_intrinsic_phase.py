from fractions import Fraction as F
from collections import Counter, defaultdict
from math import prod
import json
import random

rng = random.Random(71120261209)
counts = Counter()
for X, primes in [(120, [11,13,17,19]), (360,[17,19,23,29,31]), (600,[23,29,31,37,41,43])]:
    P = primes[0]
    h = 0
    while P**(h+1) <= X:
        h += 1
    for case in range(60):
        L = 2*P + case%17
        labels = {p:set(rng.sample(range(p), 1+case%min(p,8))) for p in primes}
        S = sum((F(len(labels[p]),p) for p in primes), F(0))
        V = 2*S+h
        rows = []
        for d in range(X//2+1,X+1):
            eligible = [p for p in primes if d%p==0]
            if not eligible or rng.randrange(4)==0:
                continue
            p = rng.choice(eligible)
            a = rng.choice(sorted(labels[p])) + p*rng.randrange(-200,201)
            if case%3==0:
                a += p*10**30
            rows.append((d,p,a,range(a,a+L*d,d)))
        if not rows:
            continue
        degree, Z, groups = Counter(), {}, defaultdict(Counter)
        for d,p,a,row in rows:
            total = 0
            for u in row:
                z = sum(u%q in labels[q] for q in primes)
                assert u%p in labels[p]
                degree[u] += 1
                Z[u] = z
                groups[u][p,u%p] += 1
                total += z
                counts['site_label_checks'] += len(primes)
            assert total <= L*V
            counts['row_bounds'] += 1
        m, s = len(rows), len(degree)
        assert sum(degree[u]*Z[u] for u in degree) <= m*L*V
        bad = sum(degree[u] for u in degree if Z[u]>8*V)
        assert 8*bad <= m*L
        sigma = max(F(1), F(s,m))
        low = sum(degree[u] for u in degree if degree[u] < L/(8*sigma))
        assert 8*low <= m*L
        for u,g in groups.items():
            assert len(g) <= Z[u]
            assert sum(g.values()) == degree[u]
            rich = sum(c for c in g.values() if 2*Z[u]*c >= degree[u])
            assert 2*rich >= degree[u]
            counts['group_checks'] += 1
        counts['families'] += 1
        counts['incidences'] += m*L
for p in range(2,60):
    for a in range(1,p):
        t = F(a,p)
        for b in range(1,60):
            rho = F(b,60)
            if rho**15 <= t**8:
                assert rho**15 <= t**8
                counts['sparse_balance'] += 1
            else:
                assert t**24 < rho**45
                counts['dense_balance'] += 1
print(json.dumps(dict(sorted(counts.items())), indent=2))
