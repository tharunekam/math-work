"""Recover the rational section passing through the fifth Andrašek input at k=3."""
import json
from sympy import QQ, Rational, Poly, factor_list, prod, factor, symbols, cancel, div
from sympy.polys.fields import field
from fractions import Fraction
from math import gcd
F,k=field('k',QQ)
b=k**4-3*k*k+1;c=k**6-7*k**4+13*k*k-3;L=b*c;H=b+c+L;J=1+b+c
xs=[k*k-5,k*k-1,k**4-2*k**3-3*k*k+6*k-1,k**4+2*k**3-3*k*k-6*k-1]
ys=[(k-2)*(k+2)*(k**3-4*k-2)*(k**3-4*k+2),
    k*k*(k*k-2)*(k**4-4*k*k+2),
    k*(k-2)*(k-1)*(k*k-3)*(k**3-4*k-2)*(k**3-3*k+1),
    k*(k+1)*(k+2)*(k*k-3)*(k**3-4*k+2)*(k**3-3*k-1)]
assert all(y*y==(1+x)*(1+b*x)*(1+c*x) for x,y in zip(xs,ys))
def plus(p,q):
    x,y=p;u,v=q
    s=(v-y)/(u-x)
    w=(s*s-H)/L-x-u
    return w,s*(x-w)-y
x,y=plus(plus((xs[1],ys[1]),(xs[2],-ys[2])),(xs[3],-ys[3]))
assert y*y==(1+x)*(1+b*x)*(1+c*x)
t=symbols('k');expr=x.as_expr();assert expr.subs(t,3)==4870844
N,D=expr.as_numer_denom()
n=Poly(N,t,domain=QQ);d=Poly(D,t,domain=QQ)
q,r=div(n,d)
assert all(v.q==1 for v in q.all_coeffs())
def positive_from(poly,K):
    coefficients=poly.shift(K).all_coeffs()
    return coefficients[-1]>0 and all(v>=0 for v in coefficients)
K=3
while not all(positive_from(g,K) for g in (r,d-r)):
    K+=1
small=[]
for value in range(3,K):
    dn=d.eval(value);nn=n.eval(value)
    assert dn>0
    if nn%dn==0:
        small.append([value,int(nn/dn)])
assert small==[[3,4870844]]
print(json.dumps(dict(numerator=str(factor(N)),denominator=str(factor(D)),quotient=str(q.as_expr()),
    remainder=str(r.as_expr()),degree=[n.degree(),d.degree()],positive_coefficient_shift=K,
    shifted_remainder=list(map(str,r.shift(K).all_coeffs())),
    shifted_denominator_minus_remainder=list(map(str,(d-r).shift(K).all_coeffs())),
    all_integral_specializations_k_at_least_three=small),indent=2))
