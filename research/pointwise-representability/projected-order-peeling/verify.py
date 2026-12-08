from fractions import Fraction as F
from math import isqrt, prod, lcm, ceil
from functools import lru_cache
P = 15000
@lru_cache(None)
def factors(n):
    f = {}
    for q in range(2, isqrt(n)+1):
        while n % q == 0:
            f[q] = f.get(q, 0)+1
            n //= q
    if n > 1: f[n] = f.get(n, 0)+1
    return f

def prime(p):
    return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))

def order(p):
    m = (p-1)//2
    for q in factors(m):
        while m%q == 0 and pow(9,m//q,p) == 1: m //= q
    v,j = 9%p,1
    while v != 1:
        v,j = v*9%p,j+1
    assert m == j and m > 1
    return m

rows = [(p,order(p)) for p in range(7,P+1,4) if prime(p)]
levels = {}
for p,m in rows:
    for q,e in factors(m).items(): levels[q] = max(levels.get(q,0),e)
M = lcm(*(m for p,m in rows))
assert M == prod(q**e for q,e in levels.items())
original_levels = levels.copy()
edges,steps = rows[:],[]
while levels:
    opts = [(q,e,sum(m%q**e == 0 for p,m in edges)) for q,e in levels.items()]
    good = [z for z in opts if z[2] < z[0]]
    chosen = []
    if good: q,e,k = max(good)
    else:
        candidates = []
        for q,e,k in opts:
            if k-q+1 > 6: continue
            hits = sorted([(m//q,p,m) for p,m in edges if m%q**e == 0 and m//q > 1],reverse=True)
            if len(hits) >= k-q+1:
                pick = hits[:k-q+1]
                candidates.append((sum(F(1,h[0]) for h in pick),q,e,k,pick))
        if not candidates: break
        _,q,e,k,chosen = min(candidates)
    before = tuple(sorted(edges))
    for new,p,m in chosen:
        assert m == q*new and new > 1 and m%q**e == 0
        edges.remove((p,m)); edges.append((p,new))
    charged = [(p,m) for p,m in edges if m%q**e == 0]
    assert len(charged) < q
    edges = [(p,m) for p,m in edges if m%q**e]
    steps.append((q,e,chosen,charged,before))
    if e == 1: del levels[q]
    else: levels[q] -= 1
pure = {q:[] for q in levels}; mixed = []
for p,m in edges:
    f = factors(m)
    assert all(e <= levels[q] for q,e in f.items())
    if len(f) == 1: pure[next(iter(f))].append(m)
    else: mixed.append((p,f))
L = {q:q**e-sum(q**e//m for m in pure[q]) for q,e in levels.items()}
assert min(L.values()) > 0
w = [(p,f,prod((min(F(1),F(q**(levels[q]-e),L[q])) for q,e in f.items()),start=F(1))) for p,f in mixed]
pen = sum((u for p,f,u in w),F(0)); raw = pen
pending = set(range(len(w))); pairs = []
while True:
    opts = [(w[i][2]*w[j][2],i,j) for i in pending for j in pending if i<j and not w[i][1].keys()&w[j][1].keys()]
    if not opts: break
    v,i,j = max(opts); pending -= {i,j}; pairs.append((i,j)); pen -= v
assert pen == F(1361,1440)
# Independent reconstruction from the core: every projection is reversed,
# every deleted row reinserted, and every charge requires the restored digit.
active = dict(edges); lev = levels.copy()
for q,e,chosen,charged,before in reversed(steps):
    assert lev.get(q,0) == e-1 and len(charged)<q
    lev[q] = e
    for p,m in charged:
        assert p not in active and factors(m)[q] == e
        active[p] = m
    for new,p,m in chosen:
        assert active[p] == new and m == q*new and factors(m)[q] == e
        active[p] = m
    assert tuple(sorted(active.items())) == before
    assert all(all(v <= lev[u] for u,v in factors(m).items()) for m in active.values())
assert active == dict(rows) and lev == original_levels
assert len({i for pair in pairs for i in pair}) == 2*len(pairs)
assert all(not w[i][1].keys()&w[j][1].keys() for i,j in pairs)
assert pen == sum((w[i][2] for i in pending),F(0))+sum((1-(1-w[i][2])*(1-w[j][2]) for i,j in pairs),F(0))
core = ceil(prod(L.values())*(1-pen))
R = core*prod(q-len(charged) for q,e,chosen,charged,before in steps)
assert 0 < R <= M
print('cutoff',P,'largest checked prime',rows[-1][0],'prime count',len(rows))
print('period',M)
print('core',sorted(levels.items()),'constraints',len(edges),'axis bounds',sorted(L.items()))
print('projected rows',sum(len(z[2]) for z in steps),'projection stages',sum(bool(z[2]) for z in steps),'peeled digits',len(steps))
print('raw penalty',raw,'paired penalty',pen,'slack',1-pen,'core survivors',core)
print('independent pairs',[(w[i][0],w[j][0]) for i,j in pairs])
print('surviving full-period classes at least',R)
print('next inert primes',[p for p in range(P+1,P+400) if p%4==3 and prime(p)][:2])
print('independent reverse reconstruction and pair audit passed')
