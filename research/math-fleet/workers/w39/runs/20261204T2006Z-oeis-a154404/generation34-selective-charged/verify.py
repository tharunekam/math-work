"""Exact integer/rational verification of charged multiplier certificates."""
from inventory import F,f,certify,proved,excluded
from sympy import factorint
from fractions import Fraction as Q
from math import gcd,isqrt,prod
from collections import Counter
import numpy as np,json
N=100000;scale=1<<30
phi=np.arange(N+1,dtype=np.int64)
for p in range(2,N+1):
    if phi[p]==p:phi[p::p]-=phi[p::p]//p
cert=json.load(open('certificate.json'));ms=sorted({m for case in cert for _,ws in case['leaves'] for m,w in ws});support={}
for m in ms:
    fac={int(p):int(e) for p,e in factorint(f[m]).items()}
    assert prod(p**e for p,e in fac.items())==f[m]
    for p in fac:certify(p)
    support[m]=set(fac)-{2}
P=np.array([p for p in range(182,N+1,2) if p not in excluded],dtype=np.int64);tail={}
for m in ms:
    q=P//np.gcd(P,m);c=np.where((m%2==1)|(q%4==0),2,1)
    v=np.minimum(scale,(scale*c+phi[q]-1)//phi[q]);d=max(1,isqrt(N//(2*m)))
    tail[m]=np.append(v,min(scale,(2*scale+d-1)//d))
hist={}
for p,v in F.items():
    Pp=len(v);us=[u for u in range(Pp) if gcd(u,Pp)==1];assert len(us)==phi[Pp]
    hist[p]={m:Counter(v[m*u%Pp] for u in us) for m in ms}
    for m in ms:assert (p in support[m])==(hist[p][m].get(0,0)==len(us))
results=[]
for case in cert:
    H=case['anchors'];k=case['k'];parity=case['parity'];leaves=case['leaves']
    assert len(set(H))==len(H) and set(H)<=F.keys() and k>=len(H)
    assert sorted(mask for mask,ws in leaves)==list(range(1<<len(H)))
    worst=Q(0);wm=None;bounds=[]
    for mask,ws in leaves:
        D={p for j,p in enumerate(H) if mask>>j&1};W=sum(w for m,w in ws)
        assert W>0 and W*scale<2**62 and len(dict(ws))==len(ws)
        assert all(0<m<len(f) and w>0 and int(m%3==0)==parity for m,w in ws)
        charge=Q(sum(w*len(support[m]-D) for m,w in ws),W)
        assert all(len(support[m]-D)<=2 for m,w in ws)
        B=Q(int(max(sum(w*tail[m] for m,w in ws))),W*scale)
        v={}
        for p,h in hist.items():
            c=Counter()
            for m,w in ws:
                for a,n in h[m].items():
                    if a:c[a]+=w*n
            vp=Q(max(c.values(),default=0),W*int(phi[len(F[p])]))
            v[p]=vp if p in D else vp-Q(sum(w for m,w in ws if p in support[m]),W)
        upper=charge+sum(v[p] for p in D)+sum(sorted([v[p] for p in v if p not in H]+[B]*k+[Q(0)]*k,reverse=True)[:k-len(D)])
        assert upper<3,(parity,mask,upper)
        if upper>worst:worst,wm=upper,mask
        bounds.append([mask,str(charge),str(B),str(upper)])
    results.append(dict(parity=parity,k=k,leaves=len(leaves),worst=str(worst),worst_decimal=float(worst),worst_mask=wm,bounds=bounds))
print(json.dumps(dict(inventory=len(F),lucas_primes=len(proved),multipliers=ms,tail_periods=len(P)+1,scale=scale,results=results),indent=2))
