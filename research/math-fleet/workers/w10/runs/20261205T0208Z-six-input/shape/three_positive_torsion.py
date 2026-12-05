"""Exact evaluation of the uniform bound and direct algebraic identity replay."""
from fractions import Fraction as F
import json
import sympy as S

def bound(B,C,x,y):
    b,c=F(1,B),F(1,C);t=b*c
    return 2*t*((1+b/y)*(1+c/y)/x+(1+b/x)*(1+c/x)/y)/(1-t/(x*y))**2
checks=[(2,3,1,2,F(118,121)),(1,3,2,3,F(286,289)),(1,2,3,4,F(494,529))]
for B,C,x,y,z in checks:
    assert bound(B,C,x,y)==z and z<1
U,V,b,c=S.symbols('U V b c')
f2=lambda x:x*(x+b)*(x+c)
A2=U*(V+b)*(V+c);B2=V*(U+b)*(U+c)
assert S.expand(f2(U)+f2(V)-(b+c+U+V)*(U-V)**2-A2-B2)==0
assert S.expand(A2-B2+(U-V)*(U*V-b*c))==0
assert S.expand(A2*B2-f2(U)*f2(V))==0
assert {a for a in range(3) if (a+1)%3==0}.isdisjoint(
    {a for a in range(3) if (2*a+1)%3==0})
print(json.dumps(dict(algebraic_identities=3,bounds=[dict(small_coefficients=[B,C],
    input_lower_bounds=[x,y],upper_bound=str(z)) for B,C,x,y,z in checks],
    last_modulus=3,coefficient_residues_first_input=[2],coefficient_residues_second_input=[1],
    scope="three distinct positive integer abscissas, nonzero two-torsion, all distinct positive integral coefficients"),
    indent=2))
