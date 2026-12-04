"""Check every finite-axis entry against exact rational reduction at small height."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'algebra'))
from rectangle_product import DATA,finite_axis,exact_pair
from sympy import primerange
P=[p for p in primerange(97,608) if p%3==1 and (37*91)%p]
coords=list(product(range(-5,6),repeat=2))
total=sent=extra=0
for i,axis in enumerate(DATA):
    rows=[exact_pair(axis,c) for c in coords]
    for p in P:
        vals=finite_axis(axis,coords,p)
        for ab,x in zip(rows,vals):
            total+=1
            if ab is None or ab[0].denominator%p==0:
                assert x==p
                sent+=1
            elif x==p:extra+=1
            else:
                a=ab[0]
                assert x==pow(a.numerator*pow(a.denominator,-1,p),3,p)
print('axis entries',total,'necessary sentinels',sent,'conservative extra sentinels',extra)
