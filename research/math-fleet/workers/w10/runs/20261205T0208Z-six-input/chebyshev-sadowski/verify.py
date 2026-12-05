"""Exact positive Sadowski-family intersection with the directed Chebyshev fourth mark."""
from fractions import Fraction as Q
from math import gcd,isqrt
from functools import cache
import json
import sympy as S

def square(n):return n>=0 and isqrt(n)**2==n
def cheb(m,z):
    a,b=1,z
    for _ in range(m):a,b=b,2*z*b-a
    return a
def run():
    t=S.symbols('t')
    b=12*t+7;c=12*t*t+19*t+8
    h=(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)
    sval=33*t*t+46*t+17
    assert S.expand(c-1-b*(t+1))==0
    assert S.expand((19*t+13)**2-9*sval)==16*(4*t*t+5*t+1).expand()
    poly=[2*t+1,8*t+3,2*h+1,(21*t+14)**2-9*sval]
    residues=[S.cancel(n.subs(t,-S.Rational(7,12))) for n in poly]
    assert residues==[-S.Rational(1,6),-S.Rational(5,3),S.Rational(13,2),-S.Rational(19,2)]
    # n=1 mod-b necessary condition over all five.
    ordinary=[]
    for v in residues:
        ds=[int(bb) for bb in S.divisors(v.p*v.p) if bb>=19 and bb%12==7]
        good=[(bb-7)//12 for bb in ds if square(int(sval.subs(t,(bb-7)//12)))]
        ordinary.append(dict(modulus_divides=int(v.p*v.p),coefficient_candidates=ds,positive_five_mark_parameters=good))
    direct=[]
    for tt in range(1,5):
        rad=int(sval.subs(t,tt))
        if not square(rad):continue
        ss=isqrt(rad);bb=12*tt+7;cc=int(c.subs(t,tt))
        xx=[tt,4*tt+1,(21*tt+13+3*ss)//2,(21*tt+13-3*ss)//2,int(h.subs(t,tt))]
        for x in xx:
            den=Q(4*(cc*x+1),bb*x+1).denominator
            assert x==tt or den**2>4*(bb-1)
            direct.append(dict(t=tt,x=x,denominator_of_2q=den,square_denominator_exceeds=den**2>4*(bb-1)))
    candidate_rows=[]
    for m in range(1,25):
        r=cheb(m,Q(-1,6))
        assert gcd(r.denominator,6)==r.denominator or all(f in [2,3] for f in S.factorint(r.denominator))
        divs=[int(bb) for bb in S.divisors(r.numerator**2) if bb>=19 and bb%12==7]
        meets=[]
        for bb in divs:
            tt=(bb-7)//12; ss2=int(sval.subs(t,tt))
            if not square(ss2):continue
            y=cheb(m,2*tt+1)
            N,rem=divmod((bb-1)*y*y-bb,bb);assert rem==0
            cc=bb*(tt+1)+1
            prod=(N+1)*(bb*N+1)*(cc*N+1)
            meets.append(dict(t=tt,s=isqrt(ss2),b=bb,N=N,last_square=square(prod)))
        candidate_rows.append(dict(m=m,max_divisor_integer=r.numerator**2,
                                    possible_b_count=len(divs),integral_five_mark_fibers=meets))
    return dict(m1_residues=list(map(str,residues)),m1_ordinary=ordinary,
                direct_small=direct,higher_powers=candidate_rows)
if __name__=='__main__':print(json.dumps(run(),indent=2))
