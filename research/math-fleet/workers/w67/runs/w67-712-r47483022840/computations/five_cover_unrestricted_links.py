# W67 K5^3: independently enumerate the normalized 8-parent census
# and exact links to 9; check unrestricted final link obstruction.
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

def masks(n,k): return [sum(1<<i for i in c) for c in combinations(range(n),k)]
def covered(f,q): return any(e&q==e for e in f)
def degrees(n,f): return [sum(e>>i&1 for e in f) for i in range(n)]
links=((6,24,96),(6,12,48),(6,12,10),(6,10,18),(6,12,24))
q8=masks(8,5)
all8=[]
for link in links:
    prefix=tuple(e|1 for e in link)
    wanted=[3-d for d in degrees(8,prefix)]
    pool=[e for e in masks(8,3) if not e&1]
    for tail in combinations(pool,5):
        if degrees(8,tail)!=wanted: continue
        f=prefix+tail
        if all(covered(f,q) for q in q8): all8.append(f)

def extensions(n,parent,budget,cap):
    caps=[q for q in masks(n,4) if not covered(parent,q)]
    d=degrees(n,parent)
    pairs=[e for e in masks(n,2) if all(not(e>>i&1) or d[i]<cap for i in range(n))]
    out=[]
    for L in combinations(pairs,budget):
        if any(x+y>cap for x,y in zip(d,degrees(n,L))): continue
        if all(covered(L,q) for q in caps):
            out.append(parent+tuple(e|(1<<n) for e in L))
    return out

def canhit(n,parent,budget,cap=None):
    caps=[q for q in masks(n,4) if not covered(parent,q)]
    d=degrees(n,parent)
    pairs=[e for e in masks(n,2) if cap is None or all(not(e>>i&1) or d[i]<cap for i in range(n))]
    hits=[sum(1<<j for j,q in enumerate(caps) if e&q==e) for e in pairs]
    opts=[[i for i,e in enumerate(pairs) if e&q==e] for q in caps]
    @lru_cache(None)
    def rec(rem,b):
        if not rem: return True
        if not b: return False
        if max((h&rem).bit_count() for h in hits)*b<rem.bit_count(): return False
        j=min((j for j in range(len(caps)) if rem>>j&1),key=lambda j:len(opts[j]))
        return any(rec(rem&~hits[i],b-1) for i in opts[j])
    return rec((1<<len(caps))-1,budget),len(caps),rec.cache_info().currsize

def canon(p):
    d=degrees(9,p)
    groups=[[i for i in range(9) if d[i]==v] for v in sorted(set(d))]
    dest=[list(range(sum(map(len,groups[:j])),sum(map(len,groups[:j+1])))) for j in range(len(groups))]
    best=None
    for perms in product(*(permutations(g) for g in dest)):
        f=dict(zip(sum(groups,[]),sum((list(a) for a in perms),[])))
        c=tuple(sorted(sum(1<<f[i] for i in range(9) if e>>i&1) for e in p))
        if best is None or c<best: best=c
    return best

print('eight',len(all8),flush=True)
for b in (4,5):
    parents=[p for p8 in all8 for p in extensions(8,p8,b,b)]
    print('nine budget',b,'parents',len(parents),flush=True)
    for cap in (None,7):
        results=[canhit(9,p,11-b,cap) for p in parents]
        print('cap',cap,'positive',sum(r[0] for r in results),'caps',Counter(r[1] for r in results),'nodes',sum(r[2] for r in results),flush=True)
parents=[p for p8 in all8 for p in extensions(8,p8,5,5)]
cs=Counter(canon(p) for p in parents)
print('13-parent canonical classes',len(cs))
print(*sorted(cs.items()),sep='\n')
