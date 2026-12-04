"""Numerical counterexample scout for an entire regular odd polygon plus freely positioned points.
For N<2m+2 the possible extra points lie on the m radial lines and have one
of finitely many signed ratios; only the radii with no seed collinearities
are sent to the witness search.
"""
import argparse
from collections import Counter,defaultdict
from itertools import combinations
import json
import math
import numpy as np

def catalogue(m):
    h=m//2; angle=2*math.pi/m; w=np.exp(1j*angle*np.arange(m))
    cos=np.cos(angle*np.arange(h+1)); A=2-2*cos[1:]
    palette=lambda ds: frozenset(round(float(t),8) for t in ds)
    AP=palette(A)
    roots=defaultdict(list)
    for i,a in enumerate(A,1):
        for j,c in enumerate(cos):
            delta=c*c-1+a
            if delta < -1e-10:continue
            for s in [-1,1]:
                r=c+s*math.sqrt(max(0,delta))
                if abs(r)<1e-6 or abs(r-1)<1e-6:continue
                roots[round(r,7)].append((i,j,s))
    rows=[]
    for r0,src in roots.items():
        i,j,s=src[0];r=cos[j]+s*math.sqrt(max(0,cos[j]**2-1+A[i-1]))
        if any(abs(((w[u]-r).conjugate()*(w[v]-r)).imag)<1e-8
                for u,v in combinations(range(m),2)):
            continue
        C=palette(1+r*r-2*r*cos)
        if len(C|AP)>m-1:continue
        rows.append((float(r),C-AP,src))
    return w,AP,rows

def set_groups(m):
    w,AP,rows=catalogue(m)
    cnt=Counter()
    possible=[]
    for i,(r,C,src) in enumerate(rows):
        for j in range(i):
            t,D,_=rows[j]
            if len(AP|C|D)<m:
                possible.append((i,j,len(AP|C|D)))
    return {'m':m,'num_radii':len(rows),'cross_extras_histogram':dict(Counter(len(x[1]) for x in rows)),
        'compatible_distinct_radii':len(possible),'compatible_pairs':[[rows[i][0],rows[j][0],n] for i,j,n in possible]}
if __name__=='__main__':
    arg=argparse.ArgumentParser()
    arg.add_argument('orders',nargs='+',type=int)
    a=arg.parse_args()
    for m in a.orders:
        print(json.dumps(set_groups(m)),flush=True)
