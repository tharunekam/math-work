"""Exact put-function checks for the one-coordinate top-block comparison."""
from fractions import Fraction as F
from math import comb
import json
for g in range(35,64):
    c=2*g-2;mu=F(c,g)
    a=F(g-1,g)**c
    x={1:a,2:4*a,3:(9-F(1,g-1))*a}
    gaps=[]
    for k in (1,2,3):
        for j in range(g+1):
            p=F(j,g)
            y=(1-p)*max(k-mu+2*p,0)+p*max(k-mu-2*(1-p),0)
            gaps.append((x[k]-y,k,j))
    gap,k,j=min(gaps)
    print(json.dumps(dict(g=g,put_strikes=3,trials=c,smallest_gap=str(gap),strike=k,high_count=j,passed=gap>=0)))
