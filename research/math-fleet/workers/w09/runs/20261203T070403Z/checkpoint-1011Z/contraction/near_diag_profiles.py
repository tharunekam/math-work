"""Exact full-chain reduced Hessian comparisons for sparse powers near the diagonal."""
from itertools import combinations
from fractions import Fraction
import json,sys,time
from negative_block_dp import values

def run(n):
    poss=sorted({0,1,n//4,n//2,n-2})
    idx=set(range(1,n))
    patterns={
        'all':idx,
        'early_half':set(range(1,(n+1)//2)),
        'late_half':set(range((n+1)//2,n)),
        'alternate':set(range(1,n,2)),
        'early_quarter':set(range(1,1+n//4)),
        'early_three_quarters':set(range(1,1+(3*n)//4)),
    }
    for p in poss:
        for tag,head in {**patterns,'without_pair':idx-{p,p+1},'above_pair':{j for j in idx if j>p+1}}.items():
            t=time.monotonic()
            a=[int(j in head) for j in range(n)]
            a[0]=n*(2*n-2)-2-sum(a)
            left,right=values(n,p,a)
            print(json.dumps(dict(n=n,k=p,pattern=tag,degrees=a,
                L=str(left),Z=str(right),positive=left>=right,ratio=(right/left if left else None),
                seconds=round(time.monotonic()-t,3))),flush=True)

if __name__=='__main__':
    for arg in sys.argv[1:]:run(int(arg))
