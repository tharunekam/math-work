"""Finite all-height set for the pairwise-coprime slope stratum at each fixed j."""
from fractions import Fraction as Q
from math import gcd,isqrt,prod
import json
from sympy import divisors
from origins import HERE,corpus


def all_coprime(B,C):
    D=C-B
    for b in divisors(C):
        for c in divisors(B):
            if c<=b:continue
            a,rem=divmod(D*b*c,C*c-B*b)
            if rem or not 0<a<b:continue
            assert D%a==0 and gcd(a,b)==gcd(a,c)==gcd(b,c)==1
            assert Q(c*(b-a),b*(c-a))==Q(B,C)
            Delta=(a+b+c)**2-4*(a*b+a*c+b*c)
            q,t=divmod(Delta,4*a*b*c)
            x2=q if q>0 and t==0 else None
            if x2:
                f=prod(1+s*x2 for s in (a,b,c))
                assert isqrt(f)**2==f
            yield dict(abc=[a,b,c],O=str(Q(B*b,b-a)),double_mark=x2)


if __name__=='__main__':
    print(json.dumps({str(r):list(all_coprime(*r.as_integer_ratio())) for r in corpus()},indent=2))
