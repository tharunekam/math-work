"""Scalar projections of Hessian L−Z, all two-level prefix substitutions."""
from math import comb
import numpy as np
from fractions import Fraction
import sys
from collections import Counter

def laws(n,t,p):
    r=2*n-2;q=t-p;ell=n-2-q
    a=Counter();b=Counter()
    jL=range(n-1) if p==1 else [0 if p==0 else n-2]
    jR=range(r+1) if p==1 else [0 if p==0 else r]
    for i in range(r):
        weight=comb(r-1,i)*t**i*(n-t)**(r-1-i)
        for j in jL:a[n*i+j]+=weight
    for x in range(ell+1):
        for y in range(q+1):
            m=comb(ell,x)*comb(q,y)
            for j in jR:b[2*n*q+2*t*x-2*(n-t)*y+j]+=m
    return a,b

def search(n,dmax=100):
    high=(0,None)
    for t in range(1,n):
        for p in range(3):
            if p>t or t-p>n-2:continue
            a,b=laws(n,t,p)
            za,zb=sum(a.values()),sum(b.values())
            ratio=n*(2*n-1)/(2*n-2)**2
            ea=np.array(list(a)); eb=np.array(list(b))
            A=np.array([v/za for v in a.values()]);B=np.array([ratio*v/zb for v in b.values()])
            for d in range(1,min(dmax, max(b))+1):
                A*=np.maximum(0,ea+1-d)/(2*n*(n-1)-1-d)
                B*=np.maximum(0,eb+1-d)/(2*n*(n-1)-1-d)
                ar,br=A.sum(),B.sum()
                if br<1e-300:break
                v=br/ar
                if v>high[0]:high=(v,(t,p,d))
                if v>1.00000000001:
                    an=sum(v*comb(e,d) for e,v in a.items() if e>=d)
                    bn=sum(v*comb(e,d) for e,v in b.items() if e>=d)
                    z=Fraction(bn*za*n*(2*n-1),an*zb*(2*n-2)**2)
                    print('FAIL',n,t,p,d,'Z/L',z,flush=True)
                    break
    print(n,high,flush=True)

if __name__=='__main__':
    for n in map(int,sys.argv[1:]):search(n)
