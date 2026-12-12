"""Exact opposed-parity Gaussian box lift; no external dependencies."""
from itertools import product, combinations
from math import gcd, isqrt
from functools import reduce
import json

def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(a): return a[0]**2+a[1]**2
def conj(a): return a[0],-a[1]
def alpha(ps,t):
    return reduce(mul,(conj(z) if (t>>j)&1 else z for j,z in enumerate(ps)),(1,0))
def prime(p): return p>1 and all(p%d for d in range(2,isqrt(p)+1))
def pmismatch(ps,t,s):
    return reduce(lambda a,b:a*b,(norm(z) for j,z in enumerate(ps) if ((t^s)>>j)&1),1)
def box(M): return list(product(range(-M,M+1),repeat=2))
def tag_points(ps,t,M):
    u=alpha(ps,t)
    return {mul(u,(2*x+1,2*y)) for x,y in box(M)}
def case(ps,tags,M):
    Q=reduce(lambda a,b:a*b,map(norm,ps),1)
    assert all(prime(norm(z)) and z[0]%2==1 and z[1]%2==0 for z in ps)
    assert len(set(map(norm,ps)))==len(ps)
    At=[tag_points(ps,t,M) for t in tags]
    A=set.union(*At); B={(-y,x) for x,y in A}
    assert len(A)==len(B) and not A&B
    # Enumerate every actual mixed edge exactly once, even when tag boxes overlap.
    K={(x-u)**2+(y-v)**2 for x,y in A for u,v in B}
    R2=max(map(norm,A)); assert R2==max(map(norm,B))
    assert reduce(gcd,K)==2
    for t in tags:
        for s in tags:
            a=alpha(ps,t); b=mul((0,1),alpha(ps,s))
            d=norm((a[0]-b[0],a[1]-b[1]))
            assert d in K
            for j,z in enumerate(ps):
                assert (d%norm(z)==0)==(((t^s)>>j)&1==0)
    def normalize(z):
        x,y=z[0]-1,z[1]
        assert (x+y)%2==0 and (y-x)%2==0
        return (x+y)//2,(y-x)//2
    A0={normalize(z) for z in A}; B0={normalize(z) for z in B}
    assert len(A0)==len(B0)==len(A) and not A0&B0
    assert {(x-u)**2+(y-v)**2 for x,y in A0 for u,v in B0}=={d//2 for d in K}
    cert=[]
    for t,s in combinations(tags,2):
        P=pmismatch(ps,t,s)
        if M*M<2*P: continue
        # For eligible tag pairs divide the common Gaussian factor via an independent
        # normalized two-grid coordinate calculation. Verify ALL odd-odd vectors.
        us=tuple(z for j,z in enumerate(ps) if ((t^s)>>j)&1)
        aa=alpha(us,sum(((t>>j)&1)<<i for i,j in enumerate(j for j in range(len(ps)) if ((t^s)>>j)&1)))
        bb=conj(aa)
        X={mul(aa,(2*x+1,2*y)) for x,y in box(M)}
        Y={mul(bb,(-2*y,2*x+1)) for x,y in box(M)}
        V={(x-u,y-v) for x,y in X for u,v in Y}
        limit=4*M*M*P; r=isqrt(limit)
        expected={(x,y) for x in range(-r,r+1) if x%2 for y in range(-r,r+1) if y%2 and x*x+y*y<=limit}
        assert expected<=V
        N={norm(z) for z in expected}
        assert all((Q//P)*d in K for d in N)
        cert.append([t,s,P,len(expected),len(N)])
    return dict(primes=[list(z) for z in ps],tags=tags,M=M,Q=str(Q),n=len(A),K=len(K),gcd=reduce(gcd,K),R2=str(R2),edges=len(A)**2,subperiod=R2<Q*Q,coverage=cert)
def cases():
    p=[(5,4),(3,8),(1,10),(3,10)] # 41,73,101,109
    for M in (1,2,3):
        for t in (1,3,5,6): yield p,[0,15,t,15^t],M
    p=[(1,2),(3,2),(1,4),(5,2),(5,4),(3,8)] # 5,13,17,29,41,73
    for M in (3,4,6):
        for t in (1,2,3): yield p,[0,63,t,63^t],M
    p=[(5,4),(3,8),(1,10),(3,10),(11,4),(11,6)] # 41,73,101,109,137,157
    for M in (1,2):
        for tags in ([0,63,1,62,2,61,3,60],[0,63,7,56,11,52,13,50]): yield p,tags,M
    p=[(9,4),(1,10),(3,10),(11,4),(11,6),(13,2)] # 97,101,109,137,157,173
    for M in (1,2,3):
        for tags in ([0,63,1,62,2,61,3,60],[0,63,7,56,11,52,13,50],[0,63,1,62,5,58,9,54]): yield p,tags,M
if __name__=='__main__':
    results=[case(*args) for args in cases()]
    print(json.dumps(results,separators=(',',':')))
