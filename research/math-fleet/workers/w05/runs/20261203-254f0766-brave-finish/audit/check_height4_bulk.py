"""Check the exact residual alphabet, shifted-width bound, and integer dual rows."""
import sys
from pathlib import Path
from fractions import Fraction
from itertools import combinations,combinations_with_replacement
from math import comb
import hashlib
import json
from height4_bulk import upper,tail
here=Path(__file__).resolve().parent

# Any disjoint signed representation of a positive integer using at most
# three digits per sign has largest bit P on its positive side and value >=P/8.
assert 8*1189<2**14
p=[1<<i for i in range(14)]
m={sum(t) for j in range(4) for t in combinations(p,j)}
assert len(m)==470 and all(1189+v not in m for v in m)
for s in range(1,41):
    p=[1<<i for i in range(s+1)]
    e={sum(t) for j in range(4) for t in combinations_with_replacement(p,j)}
    assert len(e)==sum(comb(s+1,j) for j in range(4))+s+2

# Check the polynomial tail independently by a fixed-point recurrence,
# including equality at seven arguments, enough for degree six.
def rhs(s):
    m=sum(comb(s+1,j) for j in range(4))+s+2
    return 1196+2*m*m
for s in range(22,55):
    assert tail(s)-tail(s+1)==Fraction(rhs(s),1<<s)
assert tail(30)==Fraction(31501981,268435456)
assert tail(36)==Fraction(43455089,8589934592)

rows=[]
for s,w in [(28,2250000),(29,3000000)]+[(i,((3_000_000*i**4+29**4-1)//29**4+249999)//250000*250000) for i in range(30,36)]:
    while True:
        r=upper(s,w,10240,5120)
        if r[-1]<w:break
        w+=500000
    rows.append(r)
    print(r,flush=True)
# Second calculation from raw residuals: the maximum within an active bin
# occurs at its left endpoint or at a coordinate where a residual enters.
from bisect import bisect_left,bisect_right
def check_dual(row):
    s,w,d,shift,price,den,ub=row
    powers=[1<<i for i in range(s+1)]
    e=sorted(set(sum(v) for k in range(4) for v in combinations_with_replacement(powers,k)))
    def count(x):
        return bisect_right(e,shift+w-1-x)-bisect_left(e,shift-x)
    entering={}
    intervals=[]
    for residual in reversed(e):
        x=shift-residual
        z=x//d
        entering[z]=max(entering.get(z,0),count(x))
        hi=(x+w-1)//d
        if intervals and z<=intervals[-1][1]+1:
            intervals[-1][1]=max(hi,intervals[-1][1])
        else:
            intervals.append([z,hi])
    lower_bits=[1<<i for i in range(15)]
    masks=[sum(v) for k in range(4) for v in combinations(lower_bits,k)]
    bad={a-b for a in masks for b in masks if 0<a-b<d}
    value=price*2*(d-1-len(bad))
    for zl,zh in intervals:
        for z in range(zl,zh+1):
            weight=max(count(z*d),entering.get(z,0))
            k=(weight*den+price-1)//price
            value+=den*weight*k-price*k*(k-1)//2
    assert value//den==ub<w
for r in rows:check_dual(r)
charge=sum((Fraction(r[1]+6,2**r[0]) for r in rows),tail(36))
assert charge==Fraction(481660943,17179869184)
record={'status':'integer duals and polynomial-tail certificate under paper localization assumptions','sourceSHA256':hashlib.sha256((here/'height4_bulk.py').read_bytes()).hexdigest(),'maxBitFor1189':8192,'masksCheckedFor1189':len(m),'shift':1189,'tailFrom30':str(tail(30)),'tailFrom36':str(tail(36)),'dualRows':rows,'forbiddenMasks':'all signed differences of ordinary nonnegative binary masks of weight at most three in bit positions 0 through 14 inclusive','chargeFrom28WithExtraDuals':str(charge),'independentDualReplay':True,'rootSolved':False,'leanChecked':False}
(here/'height4-bulk.json').write_text(json.dumps(record,indent=2)+'\n')
print('charge',charge,float(charge))
