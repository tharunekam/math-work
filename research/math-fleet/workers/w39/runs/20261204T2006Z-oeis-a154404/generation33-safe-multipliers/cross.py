# Independent arithmetic replay of the certificate, sharing the certified prime inventory only.
from inventory import F
from math import gcd,lcm,isqrt
from fractions import Fraction as Q
import json

def fib(n,p):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*(2*b-a)%p;d=(a*a+b*b)%p
        a,b=(d,(c+d)%p) if bit=='1' else (c,d)
    return a,b
N=100000
phi=list(range(N+1));phi[0]=0
# From sum_{d|n} phi(d)=n, rather than a prime-factor sieve.
for d in range(1,N+1):
    for j in range(2*d,N+1,d):phi[j]-=phi[d]
period={p:next(i for i in range(2,181,2) if fib(i,p)==(0,1)) for p in F}
assert all(period[p]==len(F[p]) for p in F)
cert=json.load(open('certificate.json'));original=json.load(open('verify-result.json'))
checked=0
for case,res in zip(cert,original['results']):
    H=case['anchors'];k=case['k'];parity=case['parity'];leaves=case['leaves']
    assert len(leaves)==1<<len(H) and len({mask for mask,ws in leaves})==len(leaves)
    allms=sorted({m for mask,ws in leaves for m,w in ws})
    # Exact tail vectors, no dominance reduction. Compare every distinct profile.
    profiles=set()
    for P in range(182,N+1,2):
        qs=[P//gcd(P,m) for m in allms]
        profiles.add(tuple((min(phi[q],2 if m%2 or q%4==0 else 1),phi[q]) for m,q in zip(allms,qs)))
    profiles.add(tuple((min(2,max(1,isqrt(N//(2*m)))),max(1,isqrt(N//(2*m)))) for m in allms))
    # Convert to common-denominator integer rows, checking each profile directly.
    rows=[]
    for v in profiles:
        d=lcm(*(b for a,b in v));rows.append((d,tuple(a*(d//b) for a,b in v)))
    table={mask:(Q(b),Q(u)) for mask,b,u in res['bounds']}
    cache={}
    for mask,ws in leaves:
        D={p for j,p in enumerate(H) if mask>>j&1};W=sum(w for m,w in ws)
        weights=tuple(dict(ws).get(m,0) for m in allms)
        for m,w in ws:
            assert w>0 and int(m%3==0)==parity
            n=fib(m,10**100)[0] # F_m < 10**100 for these small m
            assert m<180
            for p in [2,*D]:
                while n%p==0:n//=p
            assert n==1
        B,U=table[mask]
        if (weights,B) not in cache:
            bn,bd=B.numerator,B.denominator
            assert all(sum(x*y for x,y in zip(weights,row))*bd<=bn*W*d for d,row in rows)
            cache[weights,B]=True
        vmax={}
        for p,P in period.items():
            count={}
            for u in range(1,P):
                if gcd(u,P)!=1:continue
                for m,w in ws:
                    a=fib((m*u)%P,p)[0]
                    if a:count[a]=count.get(a,0)+w
            vmax[p]=Q(max(count.values(),default=0),W*phi[P])
        upper=sum(vmax[p] for p in D)+sum(sorted([v for p,v in vmax.items() if p not in H]+[B]*k,reverse=True)[:k-len(D)])
        assert upper==U and U<3
        checked+=1
    print(parity,k,len(leaves),len(profiles),len(cache),res['worst'])
ps=[3,7,11,17,19,23,31,41,61,107,2521,103681]
classes=[72,216,504,648]
n=fib(72,10**100)[0]
for p in [2,*ps]:
    while n%p==0:n//=p
assert n==1
mx=[]
for p in ps:
    seq=[fib(s,p)[0] for s in classes];mx.append(Q(max([seq.count(a) for a in set(seq) if a]+[0]),4))
assert list(map(str,mx))==original['cover']['maxima'] and sum(mx)==Q(5,4)
print('PASS',checked,'leaves and twelve-prime escape')
