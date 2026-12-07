"""Exhaust the degree-r projective generators in the stated small fields."""
from itertools import product, combinations
from math import gcd
from pathlib import Path
import hashlib
import json


def remainder(poly, mod, p):
    a = list(poly)
    r = len(mod)-1
    for i in range(len(a)-1,r-1,-1):
        for j in range(r):
            a[i-r+j] -= a[i]*mod[j]
    return tuple((a[i] if i<len(a) else 0)%p for i in range(r))


def times_x(z, mod, p):
    return remainder((0,)+tuple(z),mod,p)


def expected(p,r):
    if (p-1)%r and (p+1)%r:
        return 0
    phi=sum(gcd(j,r)==1 for j in range(1,r+1))
    return phi*p*(p*p-1)//2


def linear_action(mod,p,r):
    z=(1,)+(0,)*(r-1)
    for _ in range(p):
        z=times_x(z,mod,p)
    u=times_x(z,mod,p)
    for c,d in [(0,1)]+[(1,d) for d in range(p)]:
        if all((c*u[k]+d*z[k])%p==0 for k in range(2,r)):
            b=(c*u[0]+d*z[0])%p
            a=(c*u[1]+d*z[1])%p
            if (a*d-b*c)%p:
                return a,b,c,d
    return None


def group_order(A,p):
    a,b,c,d=A
    x,y,z,w=1,0,0,1
    for i in range(1,p+3):
        x,y,z,w=(x*a+y*c)%p,(x*b+y*d)%p,(z*a+w*c)%p,(z*b+w*d)%p
        if y==0 and z==0 and x==w:
            return i
    raise ValueError(A)


def classkey(xs,mod,p):
    r=len(mod)-1
    a=(1,)+(0,)*(r-1)
    for x in xs:
        if x==p:
            continue
        b=times_x(a,mod,p)
        a=tuple((bi-x*ai)%p for ai,bi in zip(a,b))
    lead=next(x for x in a if x)
    return tuple(x*pow(lead,-1,p)%p for x in a)


def sample(p,r):
    possible_divisors=[(x,1) for x in range(p)]
    if r>=4:
        possible_divisors += [(a,b,1) for a,b in product(range(p),repeat=2)
                              if all((x*x+b*x+a)%p for x in range(p))]
    count=0
    total=0
    example=None
    for lower in product(range(p),repeat=r):
        mod=lower+(1,)
        if any(not any(remainder(mod,d,p)) for d in possible_divisors):
            continue
        total+=r
        L=linear_action(mod,p,r)
        if L is None:
            continue
        assert group_order(L,p)==r
        count+=r
        if example:
            continue
        a,b,c,d=L
        def act(x):
            if x==p:
                return p if not c else a*pow(c,-1,p)%p
            den=(c*x+d)%p
            return p if not den else (a*x+b)*pow(den,-1,p)%p
        seen=set()
        keys=set()
        coverage=0
        for x in range(p+1):
            if x in seen:
                continue
            orbit=[]
            while x not in seen:
                seen.add(x)
                orbit.append(x)
                x=act(x)
            if len(orbit)>1:
                assert len(orbit)==r
                keys.add(classkey(orbit,mod,p))
                coverage+=r
        assert len(keys)==1
        key=next(iter(keys))
        assert sum(classkey(t,mod,p)==key for t in combinations(range(p+1),r))*r==coverage
        assert coverage == (p-1 if (p-1)%r==0 else p+1)
        example=dict(modulus=mod,mobius=L,target=key,covered=coverage)
    assert count==expected(p,r)
    return dict(p=p,r=r,total_degree_r=total,exceptional=count,example=example)


if __name__=='__main__':
    out=dict(script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             samples=[sample(p,r) for p,r in [(5,3),(7,3),(11,3),(13,3),
                                               (5,4),(7,4),(11,4),(7,5),(11,5)]])
    print(json.dumps(out,indent=2))
