"""Directed finite integer-u specialization of the specified Chebyshev marked input."""
import argparse
import hashlib
import json
from functools import cache
from math import isqrt
from pathlib import Path


def factors(n):
    out={}
    p=2
    while p*p<=n:
        if n%p==0:
            count=0
            while n%p==0:
                n//=p
                count+=1
            out[p]=count
        p=3 if p==2 else p+2
    if n>1:
        out[n]=1
    return out


@cache
def factor(n):
    return factors(n)


def kernel(n):
    k=1
    for p,e in factor(n).items():
        if e%2:
            k*=p
    return k


def divisors_product(a,n):
    fac={p:2*e for p,e in factor(n).items()}
    for p,e in factor(a).items():
        fac[p]=fac.get(p,0)+e
    ds=[1]
    for p,e in fac.items():
        ds=[d*p**j for d in ds for j in range(e+1)]
    return ds


def square(n):
    return n>=0 and isqrt(n)**2==n


def enumerate_models(amax,xmax,umax):
    n_shapes=n_divisors=n_integral=n_ordinary=0
    hits=[]
    for a in range(1,amax+1):
        for x in range(1,xmax+1):
            sf=kernel(a*x+1)
            for s in range(1,isqrt(umax//sf)+1):
                u=sf*s*s
                if u==1 or (u-1)%x:
                    continue
                n_shapes+=1
                for b in divisors_product(a,2*u-1):
                    if b<=a:
                        continue
                    n_divisors+=1
                    m,rem=divmod(4*(b-a)*u*(u-1)-a,a*b)
                    if rem or m<=0 or m==x:
                        continue
                    n_integral+=1
                    c=b*u+(u-1)//x
                    assert c>b and (c*x+1)==u*(b*x+1)
                    B=b*x+1
                    # F(c,m) is square iff this product is square because x is an anchor.
                    w=x*(a*x+1)*(4*(b-a)*u*(B*u-1)-a*B)
                    if not square(w):
                        continue
                    G=lambda t:(a*t+1)*(b*t+1)*(c*t+1)
                    assert square(G(m)) and square(G(x))
                    n_ordinary+=1
                    known={x,m}
                    universal,rm=divmod(c-a-b,a*b)
                    if not rm and universal>0:
                        assert square(G(universal))
                        known.add(universal)
                    hits.append(dict(a=a,b=b,c=c,x=x,u=u,chebyshev=m,marks=sorted(known)))
    return dict(bounds=dict(a_max=amax,x_max=xmax,u_max=umax),shapes=n_shapes,eligible_divisors=n_divisors,distinct_integral_input_tests=n_integral,ordinary_square_hits=n_ordinary,hits=hits)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('amax',type=int);p.add_argument('xmax',type=int);p.add_argument('umax',type=int)
    args=p.parse_args()
    r=enumerate_models(args.amax,args.xmax,args.umax)
    r['program_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(r,indent=2))
