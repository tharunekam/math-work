"""Standard-library verification of original n=3 and of H2 n=4,5,6."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb,factorial,lcm,prod
import json

@cache
def compositions(n,r):
    if n==1: return [(r,)]
    return [(j,)+tail for j in range(r+1) for tail in compositions(n-1,r-j)]

@cache
def bc(n,k):return comb(n,k) if n>=k>=0 else 0

def coeff(a,m):
    left=0;num=1
    for v,d in zip(reversed(a[1:]),reversed(m[1:])):
        left+=v
        num*=bc(left,d)
        if not num:return 0
        left-=d
    return num

def multi(r,alpha):return factorial(r)//prod(factorial(k) for k in alpha)

def smallest():
    n=3;r=4;size=n*r
    left=[(tuple(n*x for x in a),multi(r,a)) for a in compositions(n,r)]
    right=Counter()
    for bits in range(1<<n):
        s=bits.bit_count()
        right[tuple(r+2*n*((bits>>j)&1)-2*s for j in range(n))]+=1
    vals=[(1<<n)*sum(w*coeff(a,m) for a,w in left)-n**r*sum(w*coeff(a,m) for a,w in right.items()) for m in compositions(n,size)]
    assert min(vals)>=0
    return dict(n=n,polynomial='original',degree=size,tested=len(vals),minimum=min(vals),zeros=vals.count(0))

def rounded(n):
    r=2*n-2
    common=lcm(*(comb(n,t) for t in range(n+1)))
    mass=Counter()
    for bits in range(1<<n):
        s=bits.bit_count()
        sbits=bits if s<n else 0
        s=sbits.bit_count()
        q,b=divmod(r-2*s,n)
        for rb in combinations(range(n),b):
            al=tuple(q+2*((sbits>>j)&1)+(j in rb) for j in range(n))
            mass[al]+=common//comb(n,b)
    assert sum(mass.values())==(1<<n)*common
    vals=[]
    for m in compositions(n,r):
        lhs=multi(r,m)*prod((n-j)**k for j,k in enumerate(m))
        rhs=sum(w*coeff(a,m) for a,w in mass.items())
        vals.append((1<<n)*common*lhs - n**r*rhs)
    assert min(vals)>=0
    return dict(n=n,polynomial='H2',degree=r,tested=len(vals),minimum=min(vals),zeros=vals.count(0))
def main():print(json.dumps([smallest()]+[rounded(n) for n in (4,5,6)],indent=2))
if __name__=='__main__':main()
