"""Bounded occupancy check for H2."""
from functools import lru_cache
from fractions import Fraction
from math import comb
from itertools import product
import argparse

@lru_cache(None)
def moment(n,beta):
    r=2*n-2
    total=Fraction()
    if max(beta,default=0)>4:return 0
    for s in range(n):
        q,b=divmod(r-2*s,n)
        dp={(0,0):1}
        for v in beta+(0,)*(n-len(beta)):
            w={(i,j): comb(q+i+2*j,v) for i in range(2) for j in range(2) if q+i+2*j>=v}
            dp_next={}
            for (k,l),m in dp.items():
                for (i,j),u in w.items():
                    if k+i<=b and l+j<=s:
                        dest=(k+i,l+j)
                        dp_next[dest]=dp_next.get(dest,0)+m*u
            dp=dp_next
        total+=Fraction((2 if s==0 else 1)*dp.get((b,s),0),comb(n,b))
    return total  # omits 2^(-n)

def check(n):
    r=2*n-2
    worst=(Fraction(),None)
    count=0
    for b4,b3,b2,b1 in product(range(1+r//4),range(1+r//3),range(n),range(n)):
        h=b4+b3+b2+b1
        d=4*b4+3*b3+2*b2+b1
        if h>=n or d>=r:continue
        beta=(4,)*b4+(3,)*b3+(2,)*b2+(1,)*b1
        m=moment(n,beta)
        if m:
            ratio=(n*moment(n,beta+(1,))-(r-d)*m)/m
            if ratio<worst[0]:
                worst=(ratio,beta)
            count+=1
    print(n,count,worst,flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('n',type=int,nargs='+')
    ns=ap.parse_args().n
    for n in ns:check(n)
