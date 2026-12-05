"""Exhaust every allowed denominator and coefficient b at fixed bounds on a, x, num(u)."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd,isqrt
from pathlib import Path
import argparse,hashlib,json
from exceptional_fibers import factor,kernel,divisors_product,square

@cache
def all_divisors(n):
    out=[1]
    for p,e in factor(n).items():
        out=[d*p**i for d in out for i in range(e+1)]
    return sorted(out)


def run(amax,xmax,mmax):
    cnt=Counter();rows=[]
    for a in range(1,amax+1):
        for x in range(1,xmax+1):
            A=a*x+1
            for n in all_divisors(4*A):
                sf=kernel(A*n)
                if gcd(n,sf)>1:
                    continue
                for v in range(1,isqrt(mmax//sf)+1):
                    m=sf*v*v
                    if m<=n or gcd(m,n)>1 or (m-n)%x:
                        continue
                    cnt['anchor_shapes']+=1
                    for b in divisors_product(a,2*m-n):
                        if b<=a or 4*(b-a)%(n*n):
                            continue
                        c,rem=divmod((b*x+1)*m-n,n*x)
                        if rem:
                            continue
                        assert c>b
                        cnt['integral_coefficients']+=1
                        X,rem=divmod(4*(b-a)*m*(m-n)-a*n*n,a*b*n*n)
                        if rem or X<=0 or X==x:
                            continue
                        cnt['integral_distinct_marks']+=1
                        F=lambda z:(a*z+1)*(b*z+1)*(c*z+1)
                        if not square(F(X)):
                            continue
                        assert square(F(x)) and Fraction(c*x+1,b*x+1)==Fraction(m,n)
                        known={x,X}
                        z,rz=divmod(c-a-b,a*b)
                        if not rz and z>0:
                            assert square(F(z));known.add(z)
                        cnt['square_hits']+=1
                        rows.append(dict(a=a,b=b,c=c,x=x,un=m,ud=n,X=X,marks=sorted(known),root_x=isqrt(F(x)),root_X=isqrt(F(X))))
    return dict(bounds=dict(amax=amax,xmax=xmax,reduced_numerator_max=mmax),counts=dict(cnt),hits=rows)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    for v in ('amax','xmax','mmax'):
        p.add_argument(v,type=int)
    par=p.parse_args(); out=run(par.amax,par.xmax,par.mmax)
    out['program_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(out,indent=2))
