"""Symbolically verify all borrowed abscissas and the sixth-point specialization."""
import sympy as s
from pathlib import Path
import json
D=Path(__file__).resolve().parent
w,v=s.symbols('w v')
h=w*w;z=100*h-1;e=20*h-1;f=80*h+1;g=400*h-31;k=500*h-41
L=2000*h*h-200*h+9
r=[0,f*k*L,e*z*z*g]
xs=[z*z*f*k/9,z*f*g*k/9,f*(300*h-11)**2*k/49,f*g*L,9*z*e*k,-9*z*z*e*k]
A=-2*(-169-12020*h+678000*h**2-12680000*h**3+80000000*h**4);B=z*z*e*f*g*k*L
assert s.expand(r[1]+r[2]+A)==s.expand(r[1]*r[2]-B)==0
records=[]
for i,x in enumerate(xs):
    product=s.prod(x-t for t in r)
    squarefactor=1 if i<5 else 4-49*w*w
    expr=s.cancel(product/squarefactor)
    coef,parts=s.factor_list(expr)
    assert all(k%2==0 for p,k in parts) and s.sqrt(coef).is_Rational
    y=s.sqrt(coef)*s.prod(p**(k//2)for p,k in parts)
    assert s.expand(expr-y*y)==0
    records.append(dict(index=i+1,x=str(s.factor(x)),y_or_factored_y=str(y),required_square=str(squarefactor)))
w6=2*(v*v-1)/(7*(v*v+1))
assert s.factor(4-49*w6*w6-(4*v/(v*v+1))**2)==0
(D/'identities.json').write_text(json.dumps(dict(roots=list(map(str,map(s.factor,r))),sections=records,
    sixth_rational_ordinate_factor='4v/(v²+1)',source='Dujella–Peral, Construction of High Rank Elliptic Curves, §§6.4–6.5'),indent=2)+'\n')
