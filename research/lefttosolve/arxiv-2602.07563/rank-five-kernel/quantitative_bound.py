"""Bound |V(M,N,u)|/V(M,N,0) uniformly using the same five integer witnesses."""
import json
from fractions import Fraction
from itertools import product
from verify_rank5_boxes import HERE, I, D, offsets, recalculate, hom, coord

C=offsets()
patches=json.loads((HERE/'rank5-boxes.json').read_text())
result=[]
for patch in patches:
    rows,_=recalculate(C,patch)
    dx,dy=map(coord,patch['domains'])
    X=[hom([C[i,j][0] for i in I],*dx) for j in I]
    Z=[hom([X[j][p] for j in I],*dy) for p in I]
    a,b=map(int,patch['mobius'].split('/'))
    H=sum(map(abs,patch['B']))*(25*(a+b))**D
    checks=[]
    for p,q in product(I,repeat=2):
        c=rows[p,q]
        assert Z[p][q]>0
        checks.append((Fraction(c[0]-sum(map(abs,c[1:])),H*Z[p][q]),p,q))
    margin,p,q=min(checks)
    result.append(dict(domains=patch['domains'],world_relative=str(margin),indices=[p,q]))
z=min(Fraction(r['world_relative']) for r in result)
print(json.dumps(dict(comparison='abs(V(M,N,u)) / V(M,N,0)', infimum_lower_bound=str(z),
                      reciprocal_ceil=-(int((-z.denominator)//z.numerator)),patches=result),indent=2))
