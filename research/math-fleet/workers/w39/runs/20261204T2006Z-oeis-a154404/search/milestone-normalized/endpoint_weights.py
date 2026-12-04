"""Quantize a per-shift eligibility and log-density estimate for a closed interval."""
import math
import sys
from verify_candidate import sums

lo,hi=map(int,sys.argv[1:])
assert 5<=lo<=hi
for x in sums(hi):
    a=max(3,lo-x)
    b=hi-x
    eligible=(b-a+1)/(hi-lo+1)
    q=round(64*eligible*math.log((lo+hi)/2)/math.log((a+b)/2))
    print(x,q)
