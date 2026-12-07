"""Symbolic identities used in the standalone Lean extension; not a Lean compilation."""
import sympy as s
import json
x,y,a,b,c,d,C=s.symbols('x y a b c d C')
assert s.expand((b-a)*(c-a)*(c-b)-((b-a)*(c*c-a*a)-(c-a)*(b*b-a*a)))==0
rows=[[z-a,z*z-a*a,z*(z*z-C)-a*(a*a-C)] for z in (b,c,d)]
v=s.prod(v-u for i,u in enumerate([a,b,c,d]) for v in [a,b,c,d][i+1:])
assert s.expand(s.Matrix(rows).det()-v)==0
h=y*y-x**3+576*x
for offset,e,c0 in [(0,0,-8*x),(96,-24,96-8*x),(-96,24,-96-8*x)]:
    R=(x*x+576)**2 if e==0 else ((x-e)**2-1152)**2
    assert s.expand((3*x*x-576)**2-8*x*y*y+offset*y*y-R-c0*h)==0
assert 70**2+1249**2==25*70**2+1201**2==49*70**2+1151**2
print(json.dumps(dict(vandermonde_three=True,vandermonde_four=True,elliptic_polynomial_identities=3,first_triple_certificate=True),indent=2))
