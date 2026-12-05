import json
import sympy as s
from fractions import Fraction as Q
from math import isqrt
u,v,a,b,c=s.symbols('u v a b c')
A=a*b*c;B=a*b+a*c+b*c;C=a+b+c
F=A*u**3+B*u*u+C*u+1
N=A**2*u**4-2*A*C*u*u-8*A*u+C**2-4*B
p=(u-1)*A*F-N
assert s.expand(s.discriminant(p.subs(a,1),c)-b*(u+1)**2*(u+3)*(b*u+1)**2*(b*u-b+4))==0
assert s.expand(p.subs({a:1,b:u+3})-((u+2)**2-c)*(c*(u**3+4*u**2+3*u+1)-1))==0
for expr in [F.subs({a:1,b:u+3,c:(u+2)**2})-((u+1)*(u*u+3*u+1))**2,F.subs({a:1,b:4*v+4,c:(4*v+3)**2,u:v})-((v+1)*(2*v+1)*(4*v+1))**2]:
    assert s.expand(expr)==0
assert s.expand((N-4*A*F*v).subs({a:1,b:4*v+4,c:(4*v+3)**2,u:4*v+1}))==0
# Direct independent group law oracle and sparse checks near the predicted family.
controls=[]
def check(a,b,c,u):
    k=a*b*c;j=a+b+c;h=a*b+a*c+b*c
    f=(1+a*u)*(1+b*u)*(1+c*u);y=isqrt(f)
    if y*y!=f:return None
    slope=Q(3*(k*u)**2+2*h*k*u+k*j,2*k*y)
    z=(slope*slope-h-2*k*u)/k
    return int(z) if z.denominator==1 and z>0 else None
for v0 in range(1,1001):
    u0=4*v0+1;b0=u0+3;c0=(u0+2)**2
    assert check(1,b0,c0,u0)==v0
    if v0<6:controls.append([1,b0,c0,u0,v0])
hits=[]
for A0 in range(1,8):
 for B0 in range(A0+1,25):
  for C0 in range(B0+1,400):
   for U0 in range(1,40):
    z=check(A0,B0,C0,U0)
    if z is not None:
     assert (A0,B0,C0,U0)==(1,4*z+4,(4*z+3)**2,4*z+1)
     hits.append([A0,B0,C0,U0,z])
print(json.dumps({'symbolic_equalities':'passed','direct_family_cases':1000,'first_five':controls,'small_box_hits':hits},indent=2))
