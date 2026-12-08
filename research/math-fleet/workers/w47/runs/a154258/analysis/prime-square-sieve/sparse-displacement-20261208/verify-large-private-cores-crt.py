from math import gcd, isqrt
from functools import lru_cache
import json

@lru_cache(None)
def factors(n):
    f=[]
    p=2
    while p*p<=n:
        if n%p==0:
            k=1
            while n%p==0:
                n//=p; k*=p
            f.append((p,k))
        p+=1
    if n>1: f.append((n,n))
    return tuple(f)

@lru_cache(None)
def roots(q,d):
    return tuple(x for x in range(q) if (x*x-d)%q==0)

@lru_cache(None)
def crt_roots(u,d):
    rs=[0]; v=1
    for p,q in factors(u):
        inv=pow(v,-1,q)
        rs=[a+v*((b-a)*inv%q) for a in rs for b in roots(q,d%q)]
        v*=q
    return tuple(rs)

r=dict(cases=0,primeResiduals=0,rootBounds=0,selectedDivisorChecks=0,exceptionalMembershipChecks=0,privateFactorChecks=0,maxRootRatioNumerator=0,maxRootRatioDenominator=1)
for X in [101,251,503,1009]:
    ms=[m for m in range(X+1,2*X+1) if factors(m)==((m,m),)]
    for B in [5,12,24]:
        for z,R in [(7,10),(13,30),(23,100),(31,50)]:
            r['cases']+=1
            us=[u for u in range(R+1,R*z+1) if all(p<=z for p,q in factors(u))]
            seen={m:set() for m in ms}
            for d in range(-B,B+1):
                if d==0: continue
                covered=set()
                for u in us:
                    if gcd(u,d)!=1: continue
                    rs=crt_roots(u,d)
                    cap=2**(1+len(factors(u)))
                    assert len(rs)==len(set(rs)) and len(rs)<=cap
                    r['rootBounds']+=1
                    if len(rs)*r['maxRootRatioDenominator']>cap*r['maxRootRatioNumerator']:
                        r['maxRootRatioNumerator']=len(rs); r['maxRootRatioDenominator']=cap
                    for a in rs:
                        covered.update(m for m in range(X+1+(a-X-1)%u,2*X+1,u))
                for m in ms:
                    n=m*m-d
                    f=factors(n)
                    v=1
                    for p,q in f:
                        if p<=z: v*=q
                        if p>max(z,2*B):
                            assert p not in seen[m]
                            seen[m].add(p); r['privateFactorChecks']+=1
                    r['primeResiduals']+=1
                    assert (m in covered)==(v>R)
                    r['exceptionalMembershipChecks']+=1
                    if v>R:
                        assert any(v%u==0 and gcd(u,d)==1 for u in us)
                        r['selectedDivisorChecks']+=1
print(json.dumps(r,sort_keys=True,indent=2))
