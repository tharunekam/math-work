#!/usr/bin/env python3
"""Prove a uniform Padé gcd bound for fixed odd u, all odd v >= V."""
import argparse
from fractions import Fraction as Q
from math import comb, gcd, lcm
from functools import reduce


def multiply(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def cubic(a):
    return multiply(a,multiply(a,a))


def approximant(n):
    def side(sign):
        x=Q(1)
        result=[]
        for k in range(n+1):
            result.append(x*comb(2*n-k,n))
            x *= Q(3*(n-k)+sign,3*(k+1))
        return result
    p,q=side(1),side(-1)
    common=lcm(*(x.denominator for x in p+q))
    p,q=([int(common*x) for x in row] for row in (p,q))
    content=reduce(gcd,p+q)
    p,q=([x//content for x in row] for row in (p,q))
    a,b=multiply([1,1],cubic(q)),cubic(p)
    residual=[x-(b[i] if i<len(b) else 0) for i,x in enumerate(a)]
    assert residual[:2*n+1]==[0]*(2*n+1)
    tail=residual[2*n+1:]
    assert len(tail)==n+1 and min(tail)>0
    assert all(x>=y>0 for x,y in zip(p,q))
    return p,q,tail


def main():
    cli=argparse.ArgumentParser()
    cli.add_argument("V",type=int,nargs="?",default=37146)
    cli.add_argument("digits",type=int,nargs="?",default=120)
    cli.add_argument("--u",type=int,default=1)
    opt=cli.parse_args()
    V=opt.V
    u=opt.u
    assert V>=u>=1 and u%2 and opt.digits>=0
    scale=Q(u**3,V**3)
    def val(a):
        return sum(x*scale**i for i,x in enumerate(a))
    prev=None
    for n in range(1,13):
        p,q,r=approximant(n)
        assert (sum(p)-sum(q))%2==1
        common=reduce(gcd, [c*u**(3*i) for row in (p,q) for i,c in enumerate(row)])
        assert common%2
        upper=u*val(q)/(2*common)
        lower=3*q[0]**2*common/(u**(6*n+3)*val(r))
        if n==1:
            assert Q(1542*V,u**3)>=upper
        elif prev*V<upper:
            break
        gmin=int(lower*V**(3*n+2))+1
        print("degree",n,"upper",upper,"lower",lower,"minimum_g",gmin)
        if gmin>13173*10**opt.digits:
            print("all larger odd v certified",u,V,opt.digits,n)
            return
        prev=lower
    raise ValueError("chosen V or Padé depth does not reach the requested bound")


if __name__=="__main__":
    main()
