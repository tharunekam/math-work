from itertools import combinations
from collections import Counter
from functools import lru_cache
from hashlib import sha256

def masks(n,k):return [sum(1<<i for i in q) for q in combinations(range(n),k)]
D=tuple(sorted(sum(1<<int(v) for v in s) for s in '019 035 239 134 679 159 046 489 037 126 247 456 059 057 357 015 178 368 258 028'.split()))
assert len(D)==20 and all(any(q&e==e for e in D) for q in masks(10,5))

def extensions(D,n,budget,degreecap,required_degree=None,first_only=False):
    pairs=list(combinations(range(n),2)); pm=[(1<<a)|(1<<b) for a,b in pairs]
    caps=[q for q in masks(n,4) if not any(q&e==e for e in D)]
    hits=[sum(1<<j for j,q in enumerate(caps) if q&p==p) for p in pm]
    opts=[[i for i,p in enumerate(pm) if p&q==p] for q in caps]
    capacity=[degreecap-sum(bool(e&(1<<v)) for e in D) for v in range(n)]
    if min(capacity)<0:return [],0
    if required_degree is not None:
        v,d=required_degree;capacity[v]=min(capacity[v],d)
    seen=set();sol=[]
    def visit(selected,rem,left,c):
        if selected in seen:return False
        seen.add(selected)
        if required_degree is not None and capacity[v]-c[v]+left<d:return False
        if not left:
            if rem or (required_degree is not None and capacity[v]-c[v]!=d):return False
            sol.append(tuple(pm[i] for i in range(len(pm)) if selected>>i&1));return first_only
        allowed=[i for i,(a,b) in enumerate(pairs) if not selected>>i&1 and c[a] and c[b]]
        if len(allowed)<left or sum(c)<2*left:return False
        if rem:
            if max(((hits[i]&rem).bit_count() for i in allowed),default=0)*left<rem.bit_count():return False
            aset=set(allowed);j=-1;choices=None;r=rem
            while r:
                bit=r&-r;r-=bit;j=bit.bit_length()-1
                op=[i for i in opts[j] if i in aset]
                if not op:return False
                if choices is None or len(op)<len(choices):choices=op
                if len(choices)==1:break
        else:choices=allowed
        for i in choices:
            a,b=pairs[i];c[a]-=1;c[b]-=1
            stop=visit(selected|(1<<i),rem&~hits[i],left-1,c)
            c[a]+=1;c[b]+=1
            if stop:return True
        return False
    visit(0,(1<<len(caps))-1,budget,capacity.copy())
    return sol,len(seen)

A,nodes=extensions(D,10,9,9)
print('ten-parent first extensions',len(A),'states',nodes,flush=True)
counts=Counter();total=0
for i,L in enumerate(A):
    P=tuple(sorted(D+tuple(e|1<<10 for e in L)))
    assert len(P)==29 and all(any(q&e==e for e in P) for q in masks(11,5))
    B,steps=extensions(P,11,10,10,(10,1),True)
    total+=steps;counts[len(B)]+=1
    if B:
        E=P+tuple(e|1<<11 for e in B[0]);assert len(E)==39 and all(any(q&e==e for e in E) for q in masks(12,5));print('counterexample',E,flush=True);break
print('second extension histogram',sorted(counts.items()),'states',total,flush=True)
assert counts[1]==0
for L in A:
    print('first link', [''.join(str(v) for v in range(10) if p>>v&1) for p in L])
    P=tuple(sorted(D+tuple(e|1<<10 for e in L)))
    caps=[q for q in masks(11,4) if not any(q&e==e for e in P)]
    # Independent search ignores all old-degree ceilings. Restrict to one pair touching 10.
    ordinary=masks(10,2); allpairs=ordinary+[1<<10|1<<v for v in range(10)]
    hits=[sum(1<<j for j,q in enumerate(caps) if q&p==p) for p in allpairs]
    opts=[[i for i,p in enumerate(ordinary) if p&q==p] for q in caps]
    @lru_cache(None)
    def search(b,rem):
        if not rem:return True
        if not b:return False
        if max((h&rem).bit_count() for h in hits[:45])*b<rem.bit_count():return False
        j=min((j for j in range(len(caps)) if rem>>j&1),key=lambda j:len(opts[j]))
        return any(search(b-1,rem&~hits[i]) for i in opts[j])
    valid=sum(search(9,((1<<len(caps))-1)&~h) for h in hits[45:])
    print('one-spoke unrestricted successes',valid,'cache',search.cache_info(),flush=True)
