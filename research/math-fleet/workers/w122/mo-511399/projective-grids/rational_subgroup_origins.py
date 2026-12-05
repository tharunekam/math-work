"""Unbounded single-mark affine normalizations of rational-source subgroup points."""
import argparse
import json
from bisect import bisect_left, bisect_right
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from sympy import factorint, isprime
from rational_rectangles import configurations, rational_square, source_models, square

def rationalroot(z):
    a,b=isqrt(z.numerator),isqrt(z.denominator)
    assert a*a==z.numerator and b*b==z.denominator
    return F(a,b)

def group(abc,seeds,depth):
    a,b,c=abc
    scale=a*b*c
    roots=(-a*b,-a*c,-b*c)
    A=-sum(roots)
    B=sum(x*y for x,y in combinations(roots,2))
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        x,y=P; z,w=Q
        if x==z:
            if y==-w:return None
            m=(3*x*x+2*A*x+B)/(2*y)
        else:m=(w-y)/(z-x)
        X=m*m-A-x-z
        return (X,m*(x-X)-y)
    gen=[]
    for n in seeds:
        val=prod(1+t*n for t in abc)
        y=scale*rationalroot(val)
        if y: gen.extend([(scale*n,y),(scale*n,-y)])
    seen={None}; frontier=[None]
    for step in range(depth):
        nxt=set()
        for u in frontier:
            for v in gen:
                w=add(u,v)
                if w not in seen:nxt.add(w)
        frontier=nxt; seen.update(nxt)
    coords=set()
    for p in seen:
        if p is None:continue
        for q in [None,*[(r,F(0)) for r in roots]]:
            w=add(p,q)
            if w is not None and w[1]:coords.add(w[0])
    return roots,coords

def positive_quotients(N,D,p,q):
    """Every eligible k occurs either directly or via E=N-pDk dividing N(N-pD)."""
    upper=(N-1)//(D*q)
    if upper<2 or q*(q-p)*D*D>=p*N:return (),False
    if upper<=80000:return range(2,upper+1),False
    factors={}
    for val in [N,N-p*D]:
        fs=factorint(val)
        assert prod(k**e for k,e in fs.items())==val and all(isprime(k) for k in fs)
        for k,e in fs.items():factors[k]=factors.get(k,0)+e
    left,right=[1],[1]
    for k,e in sorted(factors.items(),key=lambda item:-item[1]):
        part=left if len(left)<=len(right) else right
        old=list(part)
        for j in range(1,e+1):
            part.extend(int(k)**j*v for v in old if int(k)**j*v<=N)
    right.sort()
    least=N-p*D*upper
    greatest=N-2*p*D
    def quotients():
        for h in left:
            start=bisect_left(right,(least+h-1)//h)
            end=bisect_right(right,greatest//h)
            for i in range(start,end):
                k,r=divmod(N-h*right[i],p*D)
                if not r:yield k
    return quotients(),True

def normalize(roots,coords):
    results={}; eligible=tests=divisor_sets=0
    for sign in [1,-1]:
        r,s,t=sorted(sign*y for y in roots)
        step=s-r
        ratio=(t-r)/step
        p,q=ratio.denominator,ratio.numerator
        assert 0<p<q
        xs={p*(sign*y-r)/step for y in coords}
        for T in xs:
            N,D=T.as_integer_ratio()
            if N<=q*D:continue
            ks,had_factors=positive_quotients(N,D,p,q)
            if had_factors:divisor_sets+=1
            if not ks:continue
            eligible+=1
            for k in ks:
                tests+=1
                j,rem=divmod(k*(N-p*D),N-p*D*k)
                if rem:continue
                ell,rem=divmod(k*(N-q*D),N-q*D*k)
                if rem or not square(k*j*ell):continue
                g=gcd(k-1,gcd(j-1,ell-1))
                abc=((k-1)//g,(j-1)//g,(ell-1)//g)
                o=T/k; H=(T-o)/g
                dest=results.setdefault(abc,set())
                for X in xs:
                    z=(X-o)/H
                    if z>0 and z.denominator==1 and square(prod(1+a*z.numerator for a in abc)):
                        dest.add(z.numerator)
                assert g in dest
    return dict(coordinates=len(coords),eligible=eligible,quotients=tests,factored=divisor_sets,
                models=[[list(k),sorted(v)] for k,v in sorted(results.items())])

def solve(label,abc,marks,depth):
    roots,xs=group(abc,marks,depth)
    return dict(label=label,source=[str(x) for x in abc],seeds=len(marks),**normalize(roots,xs))

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--source-file",type=Path)
    p.add_argument("--height",type=int,default=0)
    p.add_argument("--depth",type=int,default=2)
    p.add_argument("--min-marks",type=int,default=4)
    p.add_argument("--offset",type=int,default=0)
    p.add_argument("--stride",type=int,default=1)
    p.add_argument("--control",action="store_true")
    p.add_argument("--resume-from",type=Path)
    a=p.parse_args()
    if a.control:
        data=json.loads((Path(__file__).parent/"models.json").read_text())
        for v in data:
            r=solve("control",tuple(map(F,v["abc"])),[F(0),*map(F,v["marks"])],a.depth)
            assert any(k==v["abc"] and set(v["marks"])<=set(x) for k,x in r["models"])
            print(json.dumps(r,separators=(",",":")),flush=True)
    else:
        done=set()
        if a.resume_from:
            with a.resume_from.open() as f:
                for line in f:
                    row=json.loads(line)
                    done.add((row["label"],tuple(row["source"])))
        seen=set()
        idx=0
        for label,core,extra in configurations(a.height,a.source_file):
            for abc,marks in source_models(core,extra,True):
                tag=(abc,marks)
                if len(marks)<a.min_marks or tag in seen:continue
                seen.add(tag)
                if idx%a.stride==a.offset and (label,tuple(map(str,abc))) not in done:
                    print(json.dumps(solve(label,abc,marks,a.depth),separators=(",",":")),flush=True)
                idx+=1
