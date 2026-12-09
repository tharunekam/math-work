"""Check every strict density threshold from rational numerators, without floats."""
from fractions import Fraction as F
from math import factorial
import json
import sys

def exp_partial(z, n):
    return sum(z**i/factorial(i) for i in range(n+1))

rows=json.load(open(sys.argv[1],encoding='utf-8'))
lo,hi=F(4812118,10**7),F(4812119,10**7)
phi_lo,phi_hi=F(161803398,10**8),F(161803399,10**8)
assert (2*phi_lo-1)**2 < 5 < (2*phi_hi-1)**2
assert exp_partial(lo,11)+2*lo**12/factorial(12) < phi_lo
assert phi_hi < exp_partial(hi,11)
for i,(r,b) in enumerate(zip(rows,[F(3577,1000),F(3635,1000),F(797,1000),F(870,1000)],strict=True)):
    coefficient=F(int(r['numerator']),int(r['denominator']))
    if i<2:
        assert coefficient > b*hi**2
    else:
        assert coefficient < b*lo**2
print('The two high-density and two low-density thresholds were verified.')
