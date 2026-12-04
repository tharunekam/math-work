"""Exact Runge-style certificate for proper-power interval product ratios.
All computations determining bounds and residue tests are integer/rational.
NumPy only indexes exact residue tables; the final search is integer binary search.
"""
from fractions import Fraction
from math import gcd,lcm,prod
import json,sys
import sympy as S
import numpy as np
from check import power_cases,poly_data

def weighted_lower(poly,z):
    return sum(abs(c)/S.Integer(z)**i for i,c in enumerate(poly.all_coeffs()[1:],1))

def certificate(k,e,u,v):
    F,H,R,D,C,B=poly_data(k,e)
    A=F.diff()*H-e*F*H.diff()
    z=2*k
    # H/z^d > 1/2, and derivative polynomial has the sign of its leading coefficient.
    while weighted_lower(H,z)>=S.Rational(1,2) or weighted_lower(A,z)>=abs(A.LC()): z*=2
    # Try successively larger starting cutoffs; all candidates are rigorous.
    d=k//e
    h=k-d-R.degree()
    best=None
    for _ in range(24):
        c=min(1-weighted_lower(H,z),(1-S.Rational(k-1,z))**d)
        assert c>0
        U=abs(R.LC())+weighted_lower(R,z)
        E=S.Rational(D*(u+v))*U/(e*c**(e-1))
        lo,hi=0,1
        while hi**h<=E: hi*=2
        while lo+1<hi:
            mid=(lo+hi)//2
            if mid**h<=E: lo=mid
            else: hi=mid
        cap=max(z,lo)
        assert (cap+1)**h>E
        if best is None or cap<best[0]:best=(cap,z,c,U,E)
        if z>=best[0]:break
        z*=2
    cap,z,c,U,E=best
    return dict(k=k,e=e,u=u,v=v,cap=cap,z=z,denominator=D,error_power=h,error_constant=str(E),H=str(H.as_expr()),R=str(R.as_expr()),derivative_numerator=str(A.as_expr()),c=str(c),U=str(U))

def polynomial(k,x):
    return prod(x-(k+1-2*i) for i in range(1,k+1))

def residues(k,a,b,p):
    vals=[polynomial(k,x)%p for x in range(p)]
    right={a*v%p for v in vals}
    return np.array([b*v%p in right for v in vals],dtype=np.bool_)

def exact_y(k,x,a,b):
    target=b*polynomial(k,x)
    # y=x+2j. alpha<3 for every a,b in these defect-ratio lists;
    # instead verify the upper bracket directly by doubling j.
    lo,hi=0,1
    while a*polynomial(k,x+2*hi)<target:hi*=2
    while lo+1<hi:
        mid=(lo+hi)//2
        if a*polynomial(k,x+2*mid)<target:lo=mid
        else:hi=mid
    y=x+2*hi
    return y if a*polynomial(k,y)==target else None

def terminal(k,a,b,cap):
    pp=list(S.primerange(3,400));tables=[]
    for p in pp:
        t=residues(k,a,b,p)
        if not all(t):tables.append((p,t))
    tables.sort(key=lambda q:(float(q[1].sum())/q[0],q[0]))
    count=0;matches=[]
    for l in range(k+1,cap+1,2_000_000):
        X=np.arange(l,min(l+2_000_000,cap+1),2,dtype=np.int64)
        for p,t in tables:
            X=X[t[X%p]]
            if len(X)==0:break
        count+=len(X)
        for x in X:
            x=int(x);y=exact_y(k,x,a,b)
            if y is not None:matches.append([x,y])
    return dict(moduli=[p for p,t in tables],survivors=count,matches=matches,disjoint=[p for p in matches if p[1]-p[0]>=2*k],checked_centers=max(0,(cap-(k+1))//2+1))

def main():
    out=[]
    for k in range(3,31):
      for (a,b),(e,u,v) in sorted(power_cases(k).items()):
        row=certificate(k,e,u,v);row.update(a=a,b=b)
        if row['cap']<=100_000_000:
            row['terminal']=terminal(k,a,b,row['cap'])
        out.append(row)
        print(k,a,b,row['cap'],row.get('terminal',{}).get('matches'),file=sys.stderr,flush=True)
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
