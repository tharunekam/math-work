import json
from fractions import Fraction as F
from math import isqrt
import networkx as nx
import numpy as np
import sympy as sp

h,C,W,X,V,ell,D,a,A,b,x=sp.symbols('h C W X V ell D a A b x')
t=h+C
p=(t*t-(3*h*h+W))/2
q=-h**3+X
res=sp.expand(t**4-4*t*t*p+2*p*p+4*t*q-2*h*h*(3*h*h+W)+3*h**4)
newton=2*W*h*h+4*(h+C)*X+(-2*C**3+2*C*W)*h-C**4/2+C*C*W+W*W/2
assert sp.expand(res-newton)==0
assert sp.expand((6-8*(1+V/4))*C/4+(V+4*ell)*C/2-(-C/2+2*C*ell))==0
assert sp.expand((2+2*V)*ell+(V+4*ell)**2/2-2*ell*(V+4*ell)+3*ell**2-(V*V/2+(2+4*V)*ell+3*ell**2))==0
N=D**2+D/2+x
lam=D+a+a*(1-a)/D
E=sp.expand(N*(D*D+(2*a-1)*D+a)-(lam*lam-D)**2)
assert E.coeff(D,3)==sp.Rational(3,2)-2*a
assert sp.expand(E.coeff(D,2)-(x+2*a-sp.Rational(3,2)-2*a*a))==0
A1=2*A+b*b-sp.Rational(5,2)
E2=sp.expand(E.subs(a,A+A1/D))
assert sp.expand(E2.coeff(D,2)-(x+sp.Rational(7,2)-2*A-2*A*A-2*b*b))==0
coef=(6-8*A)/8+V*V/8+(V+sp.Rational(1,2))*ell+ell*ell+(b*b-1)**2
rhs=x-sp.Rational(1,4)+3*A-4*A*A-(V+sp.Rational(1,2))*ell-ell*ell
assert sp.expand((E2.coeff(D,2)-coef-(rhs-b**4)).subs(V,4*(A-1)))==0
# Check the shifted second-moment expansion in the even-root, C=0 sector.
d=h*h+ell
n=d*d+d/2+x
M=(n-2-h-b)/4
delta=h+b
l=d+A
beta=b*h-ell-A
ratio=sp.series((M*V-ell*delta+l*l+beta*beta-2*d)/n,h,sp.oo,3).removeO().expand()
assert sp.expand(ratio-(1+V/4+(2*A+b*b-sp.Rational(5,2))/h**2))==0
out=dict(symbolic_checks=7,graphs=0,actual_cubic_newton_checks=0,actual_shift_conversion_checks=0,trace_rounding_checks=0,odd_root_checks=0,even_root_integer_checks=0,even_coefficient_checks=0)
z=sp.Symbol('z')
for G in nx.graph_atlas_g():
    n=len(G)
    if n<2 or not nx.is_connected(G): continue
    a0=nx.to_numpy_array(G,dtype=np.int64)
    B=a0@a0
    if np.max(B-np.diag(np.diag(B)))>1: continue
    out['graphs']+=1
    d=int(np.min(np.diag(B))); h0=isqrt(d); ell0=d-h0*h0
    fs=sp.factor_list(sp.Poly(sp.Matrix(a0.tolist()).charpoly(z).as_expr(),z))[1]
    for f,k in fs:
        if f.degree()!=3: continue
        _,p1,p2,p3=map(int,f.all_coeffs()); t0=-p1;q0=-p3
        W2=t0*t0-2*p2
        W4=t0**4-4*t0*t0*p2+2*p2*p2+4*t0*q0
        C0=t0-h0;W0=W2-3*h0*h0;X0=q0+h0**3
        Rh=W4-2*h0*h0*W2+3*h0**4
        assert F(Rh)==2*W0*h0*h0+4*(h0+C0)*X0+(-2*C0**3+2*C0*W0)*h0-F(C0**4,2)+C0*C0*W0+F(W0*W0,2)
        assert W4-2*d*W2+3*d*d==Rh-2*ell0*W0+3*ell0**2
        out['actual_cubic_newton_checks']+=1
        out['actual_shift_conversion_checks']+=1
for L in range(-50,51):
    for H in range(1,1001):
        X0=(F(5,2)-2*L)*H+F(5,8)-F(L,2)
        assert X0.denominator==8 and X0.numerator%4==1
        out['trace_rounding_checks']+=1
        for V0 in (-4,-2):
            X1=(-F(1,2)-V0-2*L)*H
            if H%2:
                assert X1.denominator==2
                out['odd_root_checks']+=1
            else:
                assert X1.denominator==1
                out['even_root_integer_checks']+=1
    for V0,A0 in [(-4,F(0)),(-2,F(1,2))]:
        for eta in (0,1):
            eps=L%2
            val=F(eta)-F(eps,2)-F(1,4)+3*A0-4*A0*A0-(V0+F(1,2))*L-L*L
            assert val.denominator==4 and val.numerator%2==1
            out['even_coefficient_checks']+=1
assert out['actual_cubic_newton_checks']>0
print(json.dumps(out,sort_keys=True,indent=2))
