from itertools import combinations, product
from functools import lru_cache

def masks(n,k):
    return [sum(1<<i for i in c) for c in combinations(range(n),k)]
P = sorted({sum(1<<(3*((a+t*c)%3)+(b+t*d)%3) for t in range(3))
            for a,b,c,d in product(range(3),repeat=4) if c or d})
assert len(P)==12
pairs=masks(9,2)
cap=[q for q in masks(9,4) if not any(q&e==e for e in P)]
tri=[q for q in masks(9,3) if q not in P]
hits=[sum(1<<j for j,q in enumerate(cap) if q&e==e) for e in pairs]
opts=[[i for i,e in enumerate(pairs) if q&e==e] for q in cap]
seen=set(); out=set()
def search(rem,L,b):
    if L in seen:return
    seen.add(L)
    if not rem:
        if not b:out.add(L);return
        choices=[i for i in range(36) if not L>>i&1]
    else:
        if not b:return
        if max((h&rem).bit_count() for h in hits)*b<rem.bit_count():return
        j=next(j for j in range(len(cap)) if rem>>j&1)
        choices=opts[j]
    for i in choices:search(rem&~hits[i],L|1<<i,b-1)
search((1<<len(cap))-1,0,8)
print('affine',P,'caps',len(cap),'links',len(out),'states',len(seen))
positive=0; nodes=0
for L in sorted(out):
    first=[e for i,e in enumerate(pairs) if L>>i&1]
    degrees=[sum(e>>v&1 for e in first) for v in range(9)]
    assert degrees.count(4)==1 and max(degrees)==4
    v=degrees.index(4)
    extra=[q for q in tri if not any(q&e==e for e in first)]
    rows=[tuple(e for e in pairs if q&e==e and not e>>v&1)
          for q in sorted(extra,key=lambda q:not q>>v&1)+cap]
    def rec(b,rs):
        global nodes
        nodes+=1
        if not rs:return True
        if not b:return False
        return any(rec(b-1,[q for q in rs[1:] if e not in q]) for e in rs[0])
    positive+=rec(8,rows)
print('positive links',positive,'terminal calls',nodes)
assert positive==0
# Check a single representative accounts for all first links by affine maps.
first=[e for i,e in enumerate(pairs) if min(out)>>i&1]
idx={e:i for i,e in enumerate(pairs)}
orbit=set()
for a,b,c,d,e,f in product(range(3),repeat=6):
    if (a*d-b*c)%3==0:continue
    p=[3*((a*x+b*y+e)%3)+(c*x+d*y+f)%3 for x,y in product(range(3),repeat=2)]
    orbit.add(sum(1<<idx[sum(1<<p[v] for v in range(9) if m>>v&1)] for m in first))
assert orbit==out
print('orbit size',len(orbit),'representative masks',first)
