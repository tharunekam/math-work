#!/usr/bin/env python3
"""Independent permutation construction of wheel rank minima."""
import numpy as np
from math import gcd
from pathlib import Path
M=15015
base=[]
for sign in (1,-1):
    for h in range(M):
        p=2*h+sign
        if gcd(p,M)==1 and p%5 in ({1,4} if sign==1 else {2,3}): base.append(h)
base=np.array(base,dtype=np.int64)
assert len(base)==5760
mn=np.full(len(base),M+1,dtype=np.int64)
units=0
# Multiplication by each unit inverse permutes the residues, so iterate
# units directly rather than duplicating the first implementation's h scan.
for inv in range(M):
    if gcd(inv,M)!=1:continue
    units+=1
    h=base*inv%M
    h[h==0]=M
    h.sort()
    mn=np.minimum(mn,h)
assert units==5760
csv='j,min_h\n'+''.join(f'{j},{v}\n' for j,v in enumerate(mn,1))
assert Path('wheel-min.csv').read_text()==csv
for a,b,j0 in [(2,1,1),(3,1,6),(7,2,14),(4,1,23),(9,2,44),(5,1,200)]:
    assert 2*b*M>=a*len(base)
    for r,v in enumerate(mn,1):
        if r>=j0: assert 2*b*v>=a*r
        assert 2*b*(M+v)>=a*(len(base)+r)
print('PASS independent permutation of 5760 units x 5760 ranks; byte-identical CSV; six all-rank thresholds')
