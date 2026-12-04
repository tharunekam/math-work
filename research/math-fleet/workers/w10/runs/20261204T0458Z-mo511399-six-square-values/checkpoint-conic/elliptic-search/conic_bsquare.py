"""Classify norm constraints when 1+vR is square up to a scalar on the conic."""
import sympy as S
import conic_lines as H
from pathlib import Path
import json
k,v,r=H.k,H.v,H.r;q=S.Symbol('q'); f=H.f
A=S.Poly(H.C,r).nth(1);B=S.Poly(H.C,r).nth(0)
d0=f(A.subs(v,0)**2-4*B.subs(v,0));j=A.subs(v,0)/2
U=f(4*((2*q*v+2*j-A)*r+(q*v+j)**2-B)/d0/v-1/v)
a=f(U.subs(r,0));beta=f(U.coeff(r)) if S.degree(U,r)==1 else None
beta=f(S.diff(U,r))
c=1+H.m*v*(v-H.Z)
def norm(x,y):return f(x*x-A*x*y+B*y*y)
def coeffs(pol,var):return list(reversed(S.Poly(pol,var).all_coeffs()))
def test():
 N1=norm(1+a,beta)
 tang=f(S.discriminant(N1,v));zero=f(N1.subs(v,0));zz=f(N1.subs(v,H.Z))
 print('D0',d0,'beta',beta,flush=True)
 print('tangent',tang,flush=True)
 print('zero',zero,'Z',zz,flush=True)
 print('twozero res',f(S.resultant(S.fraction(zero)[0],S.fraction(zz)[0],q)),flush=True)
if __name__=='__main__': test()
