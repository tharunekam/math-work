"""Recompute the nonconstant discriminant and resultant certificates exactly."""
import json
from fractions import Fraction
from itertools import product
from math import isqrt
import sympy as S

u,w,l=S.symbols('u w l')
def f(x):return S.factor(S.cancel(x))
def num(x):return S.factor(S.cancel(x).as_numer_denom()[0])
def disc(R,k,z):
    a,b,c=R
    B=b+a*(z-k); C=c-b*k+z*B
    return f(B**2-4*a*C)
def pencil(s,x,t,y,a):
    b=(y-x)/(t-s)
    return (a,f(b-a*(s+t)),f(x-b*s+a*s*t))
def strip(p,nonzero):
    P=S.Poly(p,u,w)
    for t in nonzero:
        F=S.Poly(t,u,w)
        while P.rem(F).is_zero:P=P.exquo(F)
    return P.as_expr()
def int_divs(n):
    r=set()
    for i in range(1,isqrt(abs(n))+1):
        if n%i==0:r.update((i,abs(n)//i))
    return r
def rational_roots(poly):
    p=S.Poly(poly,u,domain=S.ZZ); ans=set()
    while p.eval(0)==0:p=p.exquo(S.Poly(u,u));ans.add(Fraction(0))
    for a,b,sign in product(int_divs(int(p.TC())),int_divs(int(p.LC())),[-1,1]):
        q=Fraction(sign*a,b)
        if p.eval(S.Rational(q.numerator,q.denominator))==0:ans.add(q)
    return ans

h_end=u-u*u/(1+w)
h_mid=1-1/(u+w)
zero_common=[u,w,u-1,w-1,u-w]
def record(name,eq1,eq2,nonzero,excluded):
    pol=[strip(num(e),nonzero) for e in [eq1,eq2]]
    res=S.factor(S.resultant(*pol,w)); fac=S.factor_list(res)[1]
    rr=set().union(*(rational_roots(z) for z,_ in fac))
    assert rr<=set(excluded)
    return dict(case=name,reduced_equations=list(map(str,pol)),resultant=str(res),
        rational_roots=list(map(str,sorted(rr))),excluded=list(map(str,excluded)))
out=[]
for name,h in [('star-own',h_mid),('star-end',h_end)]:
    a=u/(1+u);b=w/(1+w); L=(1+u)*(1+w)
    lam=f((1/(1-h)-(1+u)-L*(h-a))/((h-a)*(h-b)))
    R=pencil(a,1+u,b,1+w,lam)
    out.append(record(name,disc(R,u,a),disc(R,w,b),zero_common+[u+1,w+1],[0,1,-1]))
h=h_end;s=u*w/(u+w); R=pencil(s,u+w,h,1/(1-h),l)
eu,ew,ec=[S.Poly(disc(R,k,z),l) for k,z in [(u,s),(w,s),(1,h)]]
d2=f(eu.nth(2)-ew.nth(2));d1=f(eu.nth(1)-ew.nth(1))
assert f(eu.nth(0)-ew.nth(0))==0
res0=S.factor(S.resultant(2*u**2-u*w-u+w*w+w,u*u-w*w+1,w))
assert res0==u**2*(8*u**2-4*u+5)
lam=f(-d1/d2)
out.append(record('single-end',eu.as_expr().subs(l,lam),ec.as_expr().subs(l,lam),
    zero_common+[u+w,w+1,u*u-w*w+1],[0,1]))
print(json.dumps(dict(starAndSingleEnd=out,singleEndSlope=str(lam),singleEndDelta2=str(d2),
 singleEndDelta1=str(d1),exceptionalResultant=str(res0)),indent=2))
