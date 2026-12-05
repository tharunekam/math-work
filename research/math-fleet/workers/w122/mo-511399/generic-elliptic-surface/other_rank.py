from fractions import Fraction as F
from sections import *
import json
from sympy import symbols,discriminant,factor
x,U=symbols('x U');a=(1+x)*x**2;b=(x+1)*(x-2*x*x);c=(x+1)*x*(x-1);d=(x+1)**2
delta=factor(16*discriminant(U**3+b*U**2+a*c*U+a*a*d,U))
c4=factor(16*(b**2-3*a*c))
def height4(p):
    q=add(p,p);q=add(q,q)
    u=A*q[0];dn=u.numer.degree();dd=u.denom.degree();inf=max(0,dn-dd-4);assert (dd+inf)%2==0
    meet=(dd+inf)//2;return (F(4+2*meet,16),[dn,dd,inf,meet])
P,Q=seeds[:2]
pts=[P,Q,add(P,Q),add(P,neg(Q))]
w=[height4(p) for p in pts];(p,q,plus,minus)=[a for a,b in w]
cross=(plus-p-q)/2;assert minus==p+q-2*cross
det=p*q-cross**2
print(json.dumps(dict(delta=str(delta),c4=str(c4),degree_data_numerator_denominator_infinity_intersection=[y for _,y in w],heights_P_Q_plus_minus=[str(h) for h,o in w],pairing=str(cross),determinant=str(det),expected_full_geometric_determinant='5/16',index_squared=str(det/F(5,16))),indent=2))
