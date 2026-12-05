from collections import Counter, defaultdict
from itertools import product
from math import gcd, isqrt, prod
import json

PRIMES = [(5,13,17,29,37,41),(5,13,17,101,109,113),(5,13,17,1009,1013,1021)]
EXPECTED = [176,547,1509,1510,4624,12551,174,548,1540,1553,4807,12938,174,555,1539,1549,4864,13103]

def run(ps, t, q):
    # Build the Gaussian modulus; recover each root without modular inverse.
    g,h=1,0
    roots=[]
    for p in ps:
        a,b=next((a,isqrt(p-a*a)) for a in range(1,isqrt(p)+1) if isqrt(p-a*a)>0 and a*a+isqrt(p-a*a)**2==p)
        roots.append(next(r for r in range(p) if (a+r*b)%p==0))
        g,h=g*a-h*b,g*b+h*a
    P=prod(ps)
    assert g*g+h*h==P
    tags=[a for a in product(range(t),repeat=6) if sum(x!=0 for x in a[:3])<=1 and sum(x!=0 for x in a[3:])<=1]
    # CRT constructed from ordinary modular inverses; use floor and an offset window,
    # rather than nearest-integer reduction. Verify all selected coordinates.
    coefs=[P//p*pow(P//p,-1,p) for p in ps]
    A=[]; B=[]
    for tag in tags:
        x=sum(c*k for c,k in zip(coefs,tag))%P
        u=(x*g)//P; v=(-x*h)//P
        pool=sorted((x-g*i+h*j,-h*i-g*j) for i in range(u-5,u+6) for j in range(v-5,v+6))
        pool.sort(key=lambda w:(w[0]*w[0]+w[1]*w[1],w))
        keep=pool[:2*q]
        assert all((a+r*b)%p==k for a,b in keep for p,r,k in zip(ps,roots,tag))
        A.extend(keep[::2]); B.extend(keep[1::2])
    assert len(A)==len(B)==len(set(A))==len(set(B)) and not set(A)&set(B)
    # First aggregate all vectors; only then form the squared-norm histogram.
    V=Counter((a-c,b-d) for a,b in A for c,d in B)
    D=Counter(); F=defaultdict(list); X=max(a*a+b*b for a,b in V)
    for (a,b),m in V.items():
        norm=a*a+b*b
        delta=tuple((a+r*b)%p for p,r in zip(ps,roots))
        assert 0 in delta[:3] and 0 in delta[3:]
        d=prod(p for p,k in zip(ps,delta) if k==0)
        assert norm%d==0
        D[norm]+=m; F[(delta,norm)].append((a,b))
    forced=0; nonsingle=0
    for (delta,norm),v in F.items():
        d=prod(p for p,k in zip(ps,delta) if k==0)
        H=P*P//d
        if H>4*X:
            forced+=1
            assert len(v)==1
        if len(v)>1:
            nonsingle+=1
            a,b=v[0]
            assert all(((a-c)**2+(b-d0)**2)%H==0 for c,d0 in v)
    return dict(primes=ps,alphabet=t,q=q,n=len(A),pairs=sum(D.values()),K=len(D),gcd=gcd(*D),X=X,vectorEnergy=sum(v*v for v in V.values()),scalarEnergy=sum(v*v for v in D.values()),syndromeNormFibers=len(F),forcedFibers=forced,nonSingletonFibers=nonsingle)

if __name__=='__main__':
    out=[run(ps,t,q) for ps in PRIMES for t in (2,3) for q in (1,2,4)]
    assert [r['K'] for r in out]==EXPECTED
    print(json.dumps(out,indent=2))
