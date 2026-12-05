"""Second exact computation of U(12P), via division polynomials at U=0."""
from functools import cache
import json
from sympy import ZZ
from sympy.polys.rings import ring
from input_sections import P,A,add
Z,t=ring('t',ZZ)
a=t*(t-1)**2
b=t+(t+1)*(t-1)**2
c=1+t+(t-1)**2
b4,b6=2*a*c,4*a*a
b8=4*b*a*a-(a*c)**2
@cache
def psi(n):
    initial=[Z.zero,Z.one,2*a,b8,2*a*(b4*b8-b6*b6)]
    if n<5:return initial[n]
    m=n//2
    if n%2:return psi(m+2)*psi(m)**3-psi(m-1)*psi(m+1)**3
    return (psi(m)*(psi(m+2)*psi(m-1)**2-psi(m-2)*psi(m+1)**2)).exquo(2*a)

nu=-psi(11)*psi(13);de=psi(12)**2;g=nu.gcd(de)
nu=nu.exquo(g);de=de.exquo(g)
D=(nu.degree(),de.degree());assert D==(60,56)
p3=add(P,add(P,P));p6=add(p3,p3);u=A*add(p6,p6)[0]
def move(p):return u.field.ring.from_dict({e:u.field.domain(v) for e,v in p.items()})
assert move(nu)*u.denom==move(de)*u.numer
print(json.dumps(dict(method='independent division-polynomial recurrence at P',degrees=D,
    equality='exact cross-multiplication with tangent/chord computation',
    numerator_leading=str(nu.LC),denominator_leading=str(de.LC)),indent=2))
