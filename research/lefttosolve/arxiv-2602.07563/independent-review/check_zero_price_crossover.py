"""Test the two closed forms by independent forward recursion in exact rationals."""
from fractions import Fraction as F
from math import prod

def check(k,m):
    q=[F(1)]
    for j in range(1,k+1):
        new=[F(1)]
        for d in range(1,j+1):
            new.append(((q[d] if d<j else 0)+F(j-d+1,m)*new[-1])/(1-F(d,m)))
        q=new
    theta=F(k,m)
    # q[1] = binom(k,1) * theta * v_{k,1}.
    assert 1+q[1]/k == ((F(m,m-1)**k)-1)/theta
    assert sum(q) == prod(1/(1-F(j,m)) for j in range(1,k+1))

if __name__=="__main__":
    n=0
    for k in range(1,25):
        for m in (k+1,k+3,2*k+1,3*k,5*k*k+1,10**5+k):
            check(k,m)
            n+=1
    print(f"{n} boards; two independent exact identities per board")
