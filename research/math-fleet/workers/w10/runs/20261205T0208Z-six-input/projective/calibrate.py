"""Positive five-point control, with a nonzero common translation and individual torsion shifts."""
from fractions import Fraction as Q
from math import isqrt,prod
import json
from pair_bound import add,bound
from transport import test

A,B=104,21
origin=(Q(26),Q(130))
R=add(A,B,origin,origin)
tor=[None,(Q(-A),Q(0)),(Q(0),Q(0)),(Q(B),Q(0))]
marks=[1,4,24,97,17480760]
base=[]
for i,t in enumerate(marks):
    m=isqrt(prod(1+a*t for a in [1,5,26]))
    P=(Q(26+130*t),Q(130*m))
    U,V=add(A,B,add(A,B,P,R),tor[i%4])
    base.append((U,-V if i%2 else V))
H,i,j,ds=bound(A,B,base)
r=test(A,B,base,H,i,j)
wanted=[v for v in r['solutions'] if v['abc']==(1,5,26) and v['inputs']==marks]
assert wanted
print(json.dumps(dict(AB=[A,B],source=base,existingInputs=marks,pair=[i,j],differenceXs=ds,H=H,exactChoice=wanted[0],count=r['counts'],solutions=len(r['solutions'])),default=str,separators=(',',':')))
