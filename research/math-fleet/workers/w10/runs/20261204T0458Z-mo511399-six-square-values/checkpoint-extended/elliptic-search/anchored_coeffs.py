"""Generate all new third coefficients up to a finite bound preserving selected pairs of exact prior inputs."""
from fractions import Fraction
from math import isqrt,gcd
from itertools import combinations
from functools import cache
from pathlib import Path
import json,sys
from cf_pell import bounded
from fixed_pell import squarefree_parts

@cache
def alpha(a,b,x):
    # Factor the two smaller terms independently, then cancel their common square class.
    u,_=squarefree_parts(a*x+1);v,_=squarefree_parts(b*x+1)
    return u*v//gcd(u,v)**2

def generate(a,b,x,y,limit,work):
    if x>y:x,y=y,x
    dx,dy=alpha(a,b,x),alpha(a,b,y)
    d=x*y*dx*dy;n=(y-x)**2;ub=2*x*y*limit+x+y
    cost=1+n//(2*isqrt(d))
    if cost>work:return None,cost
    cs=set()
    for U,V in bounded(d,n,ub):
        if V%2 or U<=x+y or (U-x-y)%(2*x*y):continue
        c=(U-x-y)//(2*x*y)
        if (c*x+1)%dx or (c*y+1)%dy:continue
        if isqrt((c*x+1)//dx)**2!=(c*x+1)//dx or isqrt((c*y+1)//dy)**2!=(c*y+1)//dy:continue
        cs.add(c)
    return cs,cost

if __name__=='__main__':
    src=Path(sys.argv[1]);out=Path(sys.argv[2]);low,high,work=map(int,sys.argv[3:6])
    seeds=[];pairs={};pin={}
    for line in src.read_text().splitlines():
        a,b,c,k,*xs=map(int,line.split());assert len(xs)==k
        for x,y in combinations(sorted(xs),2):
            pairs.setdefault((a,b,x,y),set()).add(c)
    hits={};skips=[];ctrl=0;done=0
    for (a,b,x,y),coeffs in pairs.items():
        cs,cost=generate(a,b,x,y,high,work)
        if cs is None:skips.append([a,b,x,y,cost]);continue
        # Every seed coefficient is an independently known control solution.
        assert all(c in cs for c in coeffs if c<=high),(a,b,x,y,coeffs,cs)
        ctrl+=len(coeffs);done+=1
        for c in cs:
            if not max(low,b)<c<=high:continue
            key=(a,b,c);hits.setdefault(key,set()).update((x,y))
    with out.open('w') as f:
        for key,xs in sorted(hits.items()):print(*key,len(xs),*sorted(xs),file=f)
    print('paired systems',len(pairs),'completed',done,'skipped',len(skips),'existing c rediscovered checks',ctrl,'distinct new coefficients',len(hits),'3+ anchor matches',sum(len(v)>=3 for v in hits.values()))
    out.with_suffix('.json').write_text(json.dumps(dict(low_exclusive=str(low),upper_inclusive=str(high),pairs=len(pairs),complete=done,skipped=skips,control_count=ctrl,generated=len(hits)))+'\n')
