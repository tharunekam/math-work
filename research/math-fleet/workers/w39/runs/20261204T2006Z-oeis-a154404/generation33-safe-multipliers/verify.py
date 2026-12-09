from inventory import F,f,proved
from fractions import Fraction as Q
from math import gcd,isqrt
from collections import Counter
import json
N=100000
phi=list(range(N+1))
for p in range(2,N+1):
    if phi[p]==p:
        for j in range(p,N+1,p):phi[j]-=phi[j]//p
cert=json.load(open('certificate.json'))
results=[]
for case in cert:
    H=case['anchors'];k=case['k'];parity=case['parity'];leaves=case['leaves']
    assert len(set(H))==len(H) and set(H)<=F.keys() and k>=len(H)
    assert sorted(mask for mask,ws in leaves)==list(range(1<<len(H)))
    ms=sorted({m for mask,ws in leaves for m,w in ws})
    vectors=set()
    for P in range(182,N+1,2):
        qs=[P//gcd(P,m) for m in ms]
        vectors.add(tuple(min(Q(1),Q(2 if m%2 or q%4==0 else 1,phi[q])) for m,q in zip(ms,qs)))
    vectors.add(tuple(min(Q(1),Q(2,max(1,isqrt(N//(2*m))))) for m in ms))
    # Exact coordinatewise domination, independent of all leaf weights.
    kept=[]
    for v in sorted(vectors,key=sum,reverse=True):
        if not any(all(a<=b for a,b in zip(v,u)) for u in kept):kept.append(v)
    hist={}
    for p,v in F.items():
        P=len(v);us=[u for u in range(P) if gcd(u,P)==1];assert len(us)==phi[P]
        hist[p]={m:Counter(v[m*u%P] for u in us) for m in ms}
    worst=Q(0);wm=None;bounds=[]
    for mask,ws in leaves:
        D={p for j,p in enumerate(H) if mask>>j&1};W=sum(w for m,w in ws)
        assert W>0 and len(dict(ws))==len(ws)
        for m,w in ws:
            assert 0<m<len(f) and w>0 and int(m%3==0)==parity
            n=f[m]
            for p in [2,*D]:
                while n%p==0:n//=p
            assert n==1
        weights=dict(ws)
        B=max(sum(a*weights.get(m,0) for a,m in zip(v,ms))/W for v in kept)
        vmax={}
        for p,h in hist.items():
            c=Counter()
            for m,w in ws:
                for a,n in h[m].items():
                    if a:c[a]+=w*n
            vmax[p]=Q(max(c.values(),default=0),W*phi[len(F[p])])
        upper=sum(vmax[p] for p in D)+sum(sorted([v for p,v in vmax.items() if p not in H]+[B]*k,reverse=True)[:k-len(D)])
        assert upper<3,(parity,mask,upper)
        if upper>worst:worst,wm=upper,mask
        bounds.append([mask,str(B),str(upper)])
    results.append(dict(parity=parity,k=k,leaves=len(leaves),worst=str(worst),worst_mask=wm,tail_vectors=len(vectors),undominated=len(kept),bounds=bounds))
# The exact former twelve-prime obstruction wheel: all its nonzero assignments.
ps=[3,7,11,17,19,23,31,41,61,107,2521,103681]
periods=[8,16,10,36,18,48,30,40,60,72,120,144]
assert [len(F[p]) for p in ps]==periods
n=f[72]
for p in [2,*ps]:
    while n%p==0:n//=p
assert n==1
us=[u for u in range(720) if gcd(u,720)==1]
mx=[Q(max(Counter(F[p][72*u%len(F[p])] for u in us if F[p][72*u%len(F[p])]).values(),default=0),len(us)) for p in ps]
assert sum(mx)==Q(5,4)
print(json.dumps(dict(inventory=len(F),lucas_primes=len(proved),results=results,cover=dict(multiplier=72,classes=sorted({72*u%720 for u in us}),maxima=list(map(str,mx)),total=str(sum(mx)))),indent=2))
