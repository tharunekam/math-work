"""Independent arithmetic replay: doubling, exact divisibility, totient recurrence, integer ceilings."""
from inventory import F,excluded,faclog
from math import gcd,isqrt
from fractions import Fraction as Q
from collections import Counter
import json
N=100000;scale=10**9
# Independent phi computation: phi(n) via smallest-prime-factor recurrence.
spf=list(range(N+1));phi=[0]*(N+1);phi[1]=1
for p in range(2,isqrt(N)+1):
    if spf[p]==p:
        for x in range(p*p,N+1,p):
            if spf[x]==x:spf[x]=p
for x in range(2,N+1):
    p=spf[x];y=x//p;phi[x]=phi[y]*(p if y%p==0 else p-1)
def fd(n,p=None):
    if n==0:return (0,1)
    a,b=fd(n//2,p);c=a*(2*b-a);d=a*a+b*b
    if p is not None:c%=p;d%=p
    if n%2:
        return d,(c+d)%p if p is not None else c+d
    return c,d
# Independently check each complete gcd factorization by doubling and verify
# the exact omitted-period set. The common inventory's Lucas tests certify primes.
from math import prod
seen=set()
for key,fac in faclog.items():
    t=int(key);a,b=fd(t)
    assert prod(int(p)**e for p,e in fac.items())==gcd(a,b-1)
    assert all(int(p)==2 or int(p) in F for p in fac)
    seen.update(d for d in range(182,t+1,2) if t%d==0)
assert seen==excluded
cert=json.load(open('certificate.json'));ms=sorted({m for c in cert for _,ws in c['leaves'] for m,w in ws});primes=sorted(F);support={}
for m in ms:
    n=fd(m)[0];ss=set()
    for p in [2,*primes]:
        if n%p==0:
            if p!=2:ss.add(p)
            while n%p==0:n//=p
    assert n==1,(m,n)
    support[m]=ss
periods={};counts={}
for p in primes:
    P=len(F[p]);periods[p]=P
    assert fd(P,p)==(0,1) and all(fd(d,p)!=(0,1) for d in range(1,P) if P%d==0)
    U=[u for u in range(P) if gcd(u,P)==1];assert len(U)==phi[P]
    counts[p]={m:Counter(fd(m*u,p)[0] for u in U) for m in ms}
    for m in ms:assert (p in support[m])==(counts[p][m][0]==len(U))
# Bounding each summand with an alternative integer scale remains exact.
# Integer ceil(a/b) = -((-a)//b).
tails={}
for m in ms:
    out=[]
    for P in range(182,N+1,2):
        if P in excluded:continue
        q=P//gcd(P,m);c=2 if m%2==1 or q%4==0 else 1
        out.append(min(scale,-((-scale*c)//phi[q])))
    d=max(1,isqrt(N//(2*m)));out.append(min(scale,-((-2*scale)//d)));tails[m]=out
results=[]
for case in cert:
    H=case['anchors'];k=case['k'];parity=case['parity'];leaves=case['leaves'];assert sorted(mask for mask,_ in leaves)==list(range(2**len(H)))
    worst=Q(0);wm=None;charged=0
    for mask,ws in leaves:
        D={p for j,p in enumerate(H) if mask&(1<<j)};W=sum(w for m,w in ws);assert all(m%3==0 if parity else m%3!=0 for m,w in ws)
        assert W>0 and all(w>0 for m,w in ws) and len({m for m,w in ws})==len(ws)
        # For each possible residue at a short prime, use signed counts directly.
        forced=[];optional=[]
        for p in primes:
            if p in H and p not in D:continue
            U=phi[periods[p]];c=Counter();z=0
            for m,w in ws:
                h=counts[p][m];z+=w*h[0]
                for a,n in h.items():
                    if a:c[a]+=w*n
            value=Q(max(c.values(),default=0)-(0 if p in D else z),W*U)
            (forced if p in D else optional).append(value)
        # Charge primes outside D even if they are not in the actual wheel.
        C=Q(sum(w*sum(p not in D for p in support[m]) for m,w in ws),W)
        if C:charged+=1
        tt=[list(map(lambda x,w=w:x*w,tails[m])) for m,w in ws]
        B=Q(max(map(sum,zip(*tt))),W*scale)
        upper=C+sum(forced)+sum(sorted(optional+[B]*k+[Q(0)]*k,reverse=True)[:k-len(D)])
        assert upper<3,(parity,mask,upper)
        if upper>worst:worst,wm=upper,mask
    results.append(dict(parity=parity,k=k,leaves=len(leaves),charged_leaves=charged,worst=str(worst),worst_decimal=float(worst),worst_mask=wm))
print(json.dumps(dict(results=results,periods=len(periods),multipliers=len(ms),tail_periods=len(next(iter(tails.values()))),scale=scale),indent=2))
