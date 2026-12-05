"""Emit replay input lines for the single-known-point controls or the marked Pell models."""
from math import isqrt,prod
from pathlib import Path
import gzip,json,sys

mode=sys.argv[1]
if mode=='control':
    for v in range(1,129):
        abc=(1,4*v+4,(4*v+3)**2);N=prod(1+a*v for a in abc);y=isqrt(N);assert y*y==N
        print(*abc,1,v,y)
else:
    with gzip.open(sys.argv[2],'rt') as f:
        for abc,xs in map(json.loads,f):
            x=xs[0];N=prod(1+a*x for a in abc);y=isqrt(N);assert y*y==N
            if mode=='refinement':print(*abc,x)
            elif mode=='all' or (mode=='small' and abc[-1]<10**15) or (mode=='large' and abc[-1]>=10**15):
                print(*abc,2,0,1,x,y)
