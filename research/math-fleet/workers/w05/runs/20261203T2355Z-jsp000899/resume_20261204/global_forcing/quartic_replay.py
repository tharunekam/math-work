"""Exact remainder enumeration, symbolic reciprocal resultants and root signs."""
from itertools import product
import json
import sympy as sp

x, L = sp.symbols('x L')
W = (x**2-1)*(x**2+x+1)
remainders = []
for plus, minus in product((-1, 1), repeat=2):
    A, B = (plus-minus)//2, (plus+minus)//2
    for r, s in product((-1, 0, 1), repeat=2):
        if r*r-r*s+s*s != 1:
            continue
        numerator = r-B+2*A-2*s
        if numerator % 3:
            continue
        a = numerator//3
        b, c = A-a-s, A-a
        g = a*x**3+b*x*x+c*x+B-b
        f = (L*W+g).expand()
        reciprocal = (x**4*f.subs(x,1/x)).expand()
        resultant = sp.factor(sp.resultant(f,reciprocal,x))
        remainders.append({'g':str(g),'resultant':str(resultant)})
assert len(remainders)==12
records = []
for poly, values in [(x**4+2*x**3-2*x-2, ('1.10','1.11','-1.72','-1.71')),
                     (x**4-x-1, ('1.22','1.23','-0.73','-0.72'))]:
    points = list(map(sp.Rational, values))
    signs = [int(sp.sign(poly.subs(x,t))) for t in points]
    assert signs==[-1,1,1,-1] and sp.Poly(poly,x).count_roots(-sp.oo,sp.oo)==2
    alo,ahi,neglo,neghi = points
    m = abs(poly.subs(x,0))
    assert ahi*(-neglo)<m<alo**2*(-neghi)
    records.append({'polynomial':str(poly), 'rational_endpoints':list(map(str,points)),'signs':signs})
print(json.dumps({'remainders':remainders,'archimedean_checks':records},indent=2))
