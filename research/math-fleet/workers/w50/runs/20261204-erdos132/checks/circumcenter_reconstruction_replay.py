"""Exact independent arithmetic check of Cramer's rule (not Lean verification)."""
from itertools import combinations, product
from fractions import Fraction as F

pts=list(product(range(-3,4),repeat=2))
good=bad=maxden=0
for (a,b),(c,d),(e,f) in combinations(pts,3):
    det=(c-a)*(f-b)-(d-b)*(e-a)
    if not det:
        bad+=1
        continue
    p=c*c+d*d-a*a-b*b
    q=e*e+f*f-a*a-b*b
    x=F(p*(f-b)-q*(d-b),2*det)
    y=F((c-a)*q-(e-a)*p,2*det)
    assert (x-a)**2+(y-b)**2==(x-c)**2+(y-d)**2==(x-e)**2+(y-f)**2
    maxden=max(maxden,x.denominator,y.denominator)
    good+=1
assert (good,bad,maxden)==(17600,824,62)
print(dict(grid_sites=len(pts),noncollinear=good,collinear=bad,max_denominator=maxden))
