"""Symbolic and independent finite checks on the classification."""
from collections import Counter
from itertools import product
from math import isqrt
import json
import sympy as S

t,x,k,l,m,n,s,e = S.symbols('t x k l m n s e')
K,L,r,h = S.symbols('K L r h')
f=1+L*x+K*x*x
F=1+x+(x+r)*(f-1)/m
assert S.expand(m*F-(x+r)*f-(m-1)*x-(m-r))==0
assert S.factor(F.subs(x,-1))==(K-L)*(r-1)/m
assert S.cancel(F.subs(L,K)-(1+x)*(1+K*x*(x+r)/m))==0
assert S.cancel(F.subs(r,1)-(1+x)*(1+(f-1)/m))==0
Fa=F.subs(L,K+1)
diff=S.factor(Fa-(1+K*x)*(1+h*x)**2,x)
assert S.expand(diff).coeff(x,3)==K/m-K*h*h
assert S.cancel(S.expand(diff).coeff(x,2).subs(h*h,1/m)-K*((r+1)/m-2*h))==0

def cubic(k,l,x):
    b=k*t+l
    return (1+x)*(1+b*x)*(1+(1+(t+1)*b)*x)

assert S.cancel(cubic(k,l,t)-(1+t)**2*(1+t*(k*t+l))**2)==0
for K0,s0 in ((3,2),(2,3)):
    u=s0*s0*t+(s0-1)**2
    k0=s0*s0*K0;l0=1+K0*(1+(s0-1)**2)
    assert S.cancel(cubic(k0,l0,u)-((1+u)*(1+K0*u)*(1+u/s0))**2)==0
for e0 in (-1,1):
    u=s*s*t+s*s-e0*s
    assert S.cancel(cubic(4*s*s,4*(s*s-e0*s+1),u)-((1+u)*(1+2*u)*(1+2*e0*u/s))**2)==0

def predicted(k,l,m,n):
    s=isqrt(m)
    return (m,n)==(1,0) or (k,l,m,n) in ((12,7,4,1),(18,11,9,4)) or (
        s*s==m and k==4*m and n in (m-s,m+s) and l==4*(n+1))

total=screened=exact=hits=0
for k0,l0,m0,n0 in product(range(1,65),range(-7,90),range(1,17),range(-6,22)):
    total+=1
    def value(i):
        u=m0*i+n0;b=k0*i+l0
        return (1+u)*(1+b*u)*(1+(1+(i+1)*b)*u)
    # Generic square over Q forces every nonnegative square value at integer arguments.
    vals=[value(t0) for t0 in (2,3,5)]
    if any(y<0 or isqrt(y)**2!=y for y in vals):
        assert not predicted(k0,l0,m0,n0)
        continue
    screened+=1
    if (m0,n0)==(1,0):
        hits+=1
        continue
    p=S.Poly(cubic(k0,l0,m0*t+n0),t,domain=S.QQ)
    leading,factors=p.factor_list()
    yes=bool(S.sqrt(leading).is_rational) and all(a%2==0 for _,a in factors)
    assert yes==predicted(k0,l0,m0,n0)
    exact+=1;hits+=int(yes)
print(json.dumps({'coefficient_boxes':{'k':[1,64],'l':[-7,89],'m':[1,16],'n':[-6,21]},
                  'candidates':total,'survived_three_values':screened,
                  'nonuniversal_polynomials_factored':exact,'all_predicted_in_box':hits,
                  'universal_and_five_symbolic_branches_checked':True},sort_keys=True))
