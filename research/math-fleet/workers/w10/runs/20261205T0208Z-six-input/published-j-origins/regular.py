"""All heights: integer regular marked origins for a prescribed real branch ratio."""
from fractions import Fraction as Q
from math import gcd,isqrt,prod
import json
from sympy import divisors
from origins import HERE, corpus


def primitive(r,B,C):
    u,v=r.denominator,r.numerator
    q=Q(B*u*v,C*u-(C-B)*v)
    abc=(u*q.denominator,v*q.denominator,q.numerator)
    assert gcd(*abc)==1
    return abc


def directions(B,C):
    D=C-B;K=4*C*D
    for lower in divisors(K):
        upper=K//lower
        if lower>=upper:break
        if (upper-lower)%2:continue
        p=(upper-lower)//2;s=(upper+lower)//2
        if not 0<p<B:continue
        r=Q(p+s,2*D)
        assert Q(p)==D*r-C/r
        a,b,c=primitive(r,B,C)
        assert a<b<c and Q(c*(b-a),b*(c-a))==Q(B,C)
        q,t=divmod(c-a-b,a*b)
        if q<=0 or t:continue
        d=C*a-D*b
        assert p==q*d and isqrt(prod(1+h*q for h in (a,b,c)))**2==prod(1+h*q for h in (a,b,c))
        yield dict(abc=[a,b,c],q=q,O=str(Q(B*b,b-a)),pair=[lower,upper],p=p)


if __name__=='__main__':
    cfg=corpus();out={str(r):list(directions(*r.as_integer_ratio())) for r in cfg}
    print(json.dumps(out,indent=2))
