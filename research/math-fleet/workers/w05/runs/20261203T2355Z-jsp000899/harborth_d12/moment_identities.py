"""Symbolic verification of the one-entry replacement identity and the type-bound quartic."""
import json
import sympy as s
rho,R,c,e,p,M2,M3,z=s.symbols('rho R c e p M2 M3 z');A=1+rho;B=1+rho**2
m1=8*R+4*A;m2=8*R**2+16*A*R+4*B;m3=8*R**3+36*A*R**2+36*B*R+4*(1+rho**3)
R0=(7*c+9*e)/16-A;R1=R0+(c-e)/8
assert s.expand(m1.subs(R,R1)-m1.subs(R,R0)-(c-e))==0
assert s.expand(m2.subs(R,R1)-m2.subs(R,R0)-(c*c-e*e))==0
F=21*(c-e)**2-128*(c+e)*A+128*rho**2+1024*rho+128
assert s.expand(m3.subs(R,R1)-m3.subs(R,R0)-(c**3-e**3)+3*(c-e)*F/256)==0
P2=s.expand(m2.subs(R,(p-4*A)/8));P3=s.expand(m3.subs(R,(p-4*A)/8));L=s.expand(P2.subs(p,p+z)-M2)
Q=s.expand(s.Rational(3,4)*L**2+z**4/4-z*(P3.subs(p,p+z)-M3))
poly=s.Poly(Q,z);assert poly.degree()==4 and poly.LC()==s.Rational(63,256)
assert s.expand((3*z*(2*c-z)**2+z**3)/4-(c**3-(c-z)**3))==0
print(json.dumps({'first_two_replacement_residuals':[0,0],'third_residual_multiplier':'-3(c-e)/256','replacement_type_polynomial_degree':4,'leading_coefficient':str(poly.LC())}))
