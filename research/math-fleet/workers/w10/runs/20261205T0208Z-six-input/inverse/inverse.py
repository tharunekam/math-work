"""All c completing the two prescribed square inputs, through a finite height."""
import argparse
import json
from functools import lru_cache
from itertools import combinations
from math import isqrt,prod
from pathlib import Path
from sympy import divisors,factorint,sqrt_mod

@lru_cache(maxsize=65536)
def kernel(n):
    return prod(int(p) for p,e in factorint(n).items() if e%2)

@lru_cache(maxsize=16384)
def roots(d,m):
    return [0] if m==1 else tuple(map(int,sqrt_mod(d % m,m,all_roots=True)))

def solutions(d,n,vmax):
    """Positive U,v with U^2-dv^2=n and v<=vmax."""
    h=isqrt(d)
    if h*h==d:
        for l in divisors(n):
            r=n//l
            if l>=r: break
            if (l+r)%2 or (r-l)%(2*h): continue
            v=(r-l)//(2*h)
            if v<=vmax: yield (l+r)//2,v
        return
    gcd_bound=prod(int(p)**(e//2) for p,e in factorint(n).items())
    for g in divisors(gcd_bound):
        m=n//(g*g)
        for z in roots(d,m):
            p0,q0=-z,m
            num0,num1,den0,den1=0,1,1,0
            while True:
                a=(p0+h+(q0<0))//q0
                p,q=a*num1+num0,a*den1+den0
                if q*g>vmax: break
                u=m*p+z*q
                if u>0 and u*u-d*q*q==m: yield g*u,g*q
                p0=a*q0-p0
                q0=(d-p0*p0)//q0
                num0,num1,den0,den1=num1,p,den1,q

def coefficients(a,b,r,s,lo,hi):
    kr=kernel((a*r+1)*(b*r+1)); ks=kernel((a*s+1)*(b*s+1))
    A=s*kr; B=r*ks
    found=set()
    for U,v in solutions(A*B,A*(s-r),isqrt((s*hi+1)//ks)):
        u,rem=divmod(U,A)
        if rem: continue
        c,rem=divmod(kr*u*u-1,r)
        if rem or not lo<=c<=hi: continue
        assert s*c+1==ks*v*v
        for x in (r,s):
            f=(a*x+1)*(b*x+1)*(c*x+1); assert isqrt(f)**2==f
        found.add(c)
    return sorted(found)

def census(a_max,b_max,anchors,lo,hi,audit):
    output=[]
    for a in range(2,a_max+1):
        for b in range(a+1,b_max+1):
            for r,s in combinations(range(1,anchors+1),2):
                got=coefficients(a,b,r,s,max(b+1,lo),hi)
                if audit:
                    def square(c,x):
                        f=(a*x+1)*(b*x+1)*(c*x+1)
                        return isqrt(f)**2==f
                    expected=[c for c in range(max(b+1,lo),hi+1) if square(c,r) and square(c,s)]
                    assert expected==got,(a,b,r,s,expected,got)
                if got: output.append([a,b,r,s,got])
    return output

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for key in ('a_max','b_max','anchors','lo','hi'):p.add_argument(key,type=int)
    p.add_argument('output',type=Path);p.add_argument('--audit',action='store_true')
    t=p.parse_args(); result=census(t.a_max,t.b_max,t.anchors,t.lo,t.hi,t.audit)
    t.output.write_text(json.dumps(result,separators=(',',':'))+'\n')
    tally={(a,b,c) for a,b,r,s,cs in result for c in cs}
    print(json.dumps({'a_max':t.a_max,'b_max':t.b_max,'anchors':t.anchors,'lo':t.lo,'hi':t.hi,'audit':t.audit,'anchor_pair_rows':len(result),'triples':len(tally)}))
