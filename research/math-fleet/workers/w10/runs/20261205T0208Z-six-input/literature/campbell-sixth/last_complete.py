"""Complete the largest published quintuple by a uniform slope bound and certified squarefree sieve."""
from pathlib import Path
from functools import lru_cache
from hashlib import sha256
from math import prod,isqrt,gcd
from sympy import factorint
from combined import polynomial_flags, flags_cover,bound,bern_t,cover
from free_slopes import relation,cap,analyze
from contact import data
import json
@lru_cache(None)
def trial_prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))
def coeffs(p):return list(map(int,reversed(p.all_coeffs())))
def prove_min_bound(five,ranges,U):
    f=polynomial_flags(five);d=U-1
    F=[f[0]+3*d*f[1]+3*d*d*f[2]+d**3*f[3],f[1]+2*d*f[2]+d*d*f[3],f[2]+d*f[3],f[3]]
    for l,h in ranges:
        Z=[bern_t(coeffs(v),l,h) for v in F]
        assert all(min(r)>0 for r in Z) or all(max(r)<0 for r in Z)
    return U-1
def row(five,ranges,a):
    P=prod(1+a*x for x in five);f={}
    for x in five:
        for p,e in factorint(1+a*x).items():
            p=int(p);e=int(e)
            if p<=2**32 and e and trial_prime(p):f[p]=f.get(p,0)+e
    d=prod(p for p,e in f.items() if e%2)
    assert P%d==0 and gcd(a,d)==1
    assert all(P%p**e==0 and (P//p**e)%p!=0 for p,e in f.items())
    q=isqrt(P//d);known=(q*q==P//d)
    candidates=[];hist=[]
    for l,h in ranges:
        if known:
            R=isqrt((1+a*h)//d);L=isqrt((a*l)//d)+1
            ts=[(d*z*z-1)//a for z in range(L,R+1) if (d*z*z-1)%a==0]
            hist.append(dict(rootLower=L,rootUpper=R,candidates=ts))
        else:
            r=(-pow(a,-1,d))%d;start=l+(r-l)%d
            assert (h-start)//d<10000
            ts=list(range(start,h+1,d));hist.append(dict(first=start,step=d,candidates=ts))
        for t in ts:
            assert l<=t<=h
            if isqrt(P*(1+a*t))**2==P*(1+a*t):candidates.append(t)
    return dict(a=a,knownSquarefreeDivisor=d,cofactorSquare=known,trialPrimes=sorted(p for p,e in f.items() if e%2),intervals=hist,squareProduct=candidates)
def main():
    p=Path(__file__).resolve().parents[2]/'published/table.json';r=json.loads(p.read_bytes())[-1]
    five=[x for x,y in r['marks']];T=bound(five)
    flags,n=flags_cover(five,T-1);rr,stat=cover(five,flags,200000000000)
    U=prove_min_bound(five,rr,4)
    rows=[row(five,rr,a) for a in range(1,U+1)]
    verified=[]
    for z in rows:
        for t in z['squareProduct']:
            d=dict(charts=0,positiveRatio=0,squareConstant=0,hits=[])
            analyze((*five,t),z['a'],d);verified.append(dict(t=t,a=z['a'],**d))
    print(json.dumps(dict(sourceSHA256=sha256(p.read_bytes()).hexdigest(),abc=r['abc'],five=five,upper=T,flagBoxes=n,flags=flags,rolle=rr,rolleStats=stat,leastSlopeMax=U,sieve=rows,verified=verified,status='complete'),separators=(',',':')))
if __name__=='__main__':main()
