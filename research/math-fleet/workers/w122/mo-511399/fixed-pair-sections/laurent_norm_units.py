"""Classify Laurent unit pencils by a rational polynomial gcd."""
from flint import fmpq as Q, fmpq_poly as P
from math import isqrt
from collections import Counter
import json,sys
R=P([0,1]); one=P([1]); zero=P([])

def classify(a,b,u,v,h):
    ell=Q(v-u,4*u*v); c0=Q(-u-v,2*u*v)
    j=Q(b-a,4*a*b); x0=Q(-a-b,2*a*b)
    degree=2*h+2
    p=[zero for _ in range(degree+1)]
    for i,ci in enumerate([1,c0/ell,1]):
        for k,ck in [(0,one),(h,x0*R),(2*h,j**2*R**2)]:
            p[i+k]=p[i+k]+ci*ck
    p[h+1]+=R/ell
    root=[one]
    for i in range(1,h+2):
        root.append((p[i]-sum((root[j]*root[i-j] for j in range(1,i)),zero))/2)
    gcd=zero
    for i in range(h+2,degree+1):
        rhs=sum((root[j]*root[i-j] for j in range(i-h-1,h+2)),zero)
        gcd=gcd.gcd(p[i]-rhs)
        if gcd.degree()==0:break
    assert not gcd.is_zero()
    # r=0 is excluded since both unit exponents occur.
    while gcd[0]==0:gcd//=R
    return [list(map(str,s.coeffs())) for s,e in gcd.factor()[1]]

if __name__=='__main__':
    for line in open(sys.argv[1]):
        if not line[0].isdigit():continue
        a,b,u,v=map(int,line.split())
        print(json.dumps([[a,b,u,v],{h:s for h in range(1,12,2) if (s:=classify(a,b,u,v,h))}],separators=(',',':')))
