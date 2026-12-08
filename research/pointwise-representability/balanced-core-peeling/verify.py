from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, isqrt, lcm, prod

P = 16000
@lru_cache(None)
def factors(n):
    f = {}
    for q in range(2, isqrt(n)+1):
        while n % q == 0:
            f[q] = f.get(q, 0)+1; n //= q
    if n > 1: f[n] = 1
    return f

def prime(p):
    return p >= 2 and all(p%d for d in range(2, isqrt(p)+1))

def order(p):
    m = (p-1)//2
    for q in factors(m):
        while m%q == 0 and pow(9,m//q,p) == 1: m //= q
    x,j = 9%p,1
    while x != 1: x,j = x*9%p,j+1
    assert m == j and m > 1
    return m

rows = {p:order(p) for p in range(7,P+1,4) if prime(p)}
levels = {}
for m in rows.values():
    for q,e in factors(m).items(): levels[q] = max(levels.get(q,0),e)
original = levels.copy(); edges = rows.copy(); steps = []
M = lcm(*rows.values())
assert M == prod(q**e for q,e in levels.items())
while levels:
    axes = defaultdict(list)
    for p,m in edges.items():
        for q,v in factors(m).items(): axes[q].append((p,m,v))
    good,projections = [],[]
    for q,e in levels.items():
        top = [(p,m) for p,m,v in axes[q] if v == e]
        k = len(top)
        if k < q: good.append((q,e))
        elif k-q+1 <= 7:
            eligible = sorted([(m//q,p,m) for p,m in top if m//q>1],reverse=True)
            if len(eligible) >= k-q+1:
                pick = eligible[:k-q+1]
                projections.append((sum(F(1,z[0]) for z in pick),q,e,pick))
    chosen = []
    if good: q,e = max(good)
    elif projections:
        _,q,e,chosen = min(projections)
        for new,p,m in chosen:
            assert edges[p] == m and m == q*new and m%q**e == 0 and new>1
            edges[p] = new
    else: break
    hits = [(p,m) for p,m in edges.items() if m%q**e == 0]
    assert len(hits) < q
    for p,m in hits: del edges[p]
    steps.append((q,e,chosen,hits))
    if e == 1: del levels[q]
    else: levels[q] -= 1

# Verify all original constraints and digit charges by reverse reconstruction.
active = edges.copy(); lev = levels.copy()
for q,e,chosen,hits in reversed(steps):
    assert lev.get(q,0) == e-1 and len(hits)<q
    lev[q] = e
    for p,m in hits:
        assert p not in active and factors(m)[q] == e
        active[p] = m
    for new,p,m in chosen:
        assert active[p] == new and m == q*new and factors(m)[q] == e
        active[p] = m
    assert all(all(v <= lev[u] for u,v in factors(m).items()) for m in active.values())
assert active == rows and lev == original

# Balanced sequential measure: at every digit at least q-c[q,v] choices.
pure = {q:Counter() for q in levels}; mixed = []
for p,m in sorted(edges.items()):
    f = factors(m)
    assert all(v <= levels[q] for q,v in f.items())
    if len(f) == 1:
        q,v = next(iter(f.items())); pure[q][v] += 1
    else: mixed.append((p,f))
assert all(k<q for q,c in pure.items() for k in c.values())
cap = {q:{v:F(1,prod(q-pure[q][j] for j in range(1,v+1)))
          for v in range(1,e+1)} for q,e in levels.items()}
w = [(p,f,prod(cap[q][v] for q,v in f.items())) for p,f in mixed]
pending = set(range(len(w))); groups = []
while pending:
    i = max(pending,key=lambda i:(w[i][2],-i)); pending.remove(i)
    g = [i]; used = set(w[i][1])
    for j in sorted(pending,key=lambda j:(w[j][2],-j),reverse=True):
        if not used.intersection(w[j][1]): g.append(j); used.update(w[j][1])
    pending.difference_update(g); groups.append(g)
assert sorted(i for g in groups for i in g) == list(range(len(w)))
for g in groups:
    assert sum(len(w[i][1]) for i in g) == len(set().union(*(w[i][1] for i in g)))
pen = sum((1-prod(1-w[i][2] for i in g) for g in groups),F(0))
# Independent inclusion-exclusion check on the small disjoint-support groups.
from itertools import combinations
ie = sum((sum((-1)**(k+1)*prod(w[i][2] for i in sub)
              for k in range(1,len(g)+1) for sub in combinations(g,k))
          for g in groups),F(0))
assert ie == pen < 1
pointcap = prod(cap[q][e] for q,e in levels.items())
core = ceil((1-pen)/pointcap)
R = core*prod(q-len(hits) for q,e,chosen,hits in steps)
assert 0<R<=M
print('cutoff',P,'prime count',len(rows),'largest checked',max(rows))
print('core',sorted(levels.items()),'constraints',len(edges),'mixed',len(mixed))
print('pure digit counts',[(q,sorted(pure[q].items())) for q in sorted(pure)])
print('projected',sum(len(z[2]) for z in steps),'peeled',len(steps))
print('raw weighted penalty',sum(u for p,f,u in w),'grouped penalty',pen,'slack',1-pen)
print('maximum atom',pointcap,'core survivors at least',core)
print('next inert primes',[p for p in range(P+1,P+400) if p%4==3 and prime(p)][:2])
from hashlib import sha256
print('period digits',len(str(M)),'sha256',sha256(str(M).encode()).hexdigest())
print('survivor bound digits',len(str(R)),'sha256',sha256(str(R).encode()).hexdigest())
print('order replay, reverse reconstruction and inclusion-exclusion passed')
