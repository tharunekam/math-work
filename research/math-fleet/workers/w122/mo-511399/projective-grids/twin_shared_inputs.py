"""Compute every input shared by both square completions in each family."""
import argparse
import json
from collections import Counter,defaultdict
from math import isqrt
from pathlib import Path
from sympy import factorint
from twin_pell_family import models
def shared(h):
    factors=factorint(h-1)
    for p,e in factorint(h+1).items():factors[p]=factors.get(p,0)+e
    # Split prime-power assignments into balanced groups and match u/v modulo h.
    # This implements h | u+v without constructing the full divisor product.
    half=[[],[]];sizes=[1,1]
    for p,e in sorted(factors.items(),key=lambda z:-z[1]):
        p=int(p);e=int(e);i=0 if sizes[0]<=sizes[1] else 1
        options=[(p**j,p**(e-s-j),p**s) for s in (0,1) for j in range(e-s+1)]
        half[i].append(options);sizes[i]*=len(options)
    def states(parts):
        values=[(1,1,1)]
        for choices in parts:
            values=[(a*u,b*v,c*r) for a,b,c in values for u,v,r in choices]
        return values
    left=defaultdict(list)
    for u,v,r in states(half[0]):
        left[(u*pow(v,-1,h))%h].append((u,v,r))
    result=set()
    for u2,v2,r2 in states(half[1]):
        key=(-v2*pow(u2,-1,h))%h
        for u1,v1,r1 in left.get(key,()):
            u,v,r=u1*u2,v1*v2,r1*r2
            if v<=u or (u+v)%(2*h) or (u-v)%2:continue
            P=(u+v)//(2*h);x=r*P*P-1
            if x>0:
                assert isqrt((1+x)*(1+h*h*x))**2==(1+x)*(1+h*h*x)
                result.add(x)
    return result
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('tmax',type=int);ap.add_argument('exponent',type=int);ap.add_argument('box',type=Path);ap.add_argument('dest',type=Path)
    g=ap.parse_args();pool=models(g.tmax,g.exponent,g.box)
    groups=defaultdict(set)
    for (a,b,c),seeds in pool.items():
        if a!=1:continue
        for t in (x+1 for x in seeds):
            if not 2<=t<=g.tmax:continue
            L=2*t*(2*t-1)*(4*t-3);h=4*L-1
            if tuple(sorted((b,c,h*h))) in pool and L-1 in seeds:
                groups[t].add((b,c))
    summary=Counter();total=0;candidate_n=0
    with g.dest.open('w') as out:
        for t,rows in sorted(groups.items()):
            L=2*t*(2*t-1)*(4*t-3);h=4*L-1
            possible=shared(h)
            assert {t-1,L-1}<=possible
            candidate_n+=len(possible)
            for a,b in rows:
                hits=[]
                for x in sorted(possible):
                    product=(1+a*x)*(1+b*x)*(1+x)
                    if isqrt(product)**2==product:hits.append(x)
                assert {t-1,L-1}<=set(hits)
                summary[len(hits)]+=1;total+=1
                if len(hits)>2:print(json.dumps(dict(t=t,a=a,b=b,c2=h*h,inputs=hits)),file=out,flush=True)
    print(json.dumps(dict(tmax=g.tmax,instances=len(groups),pairs=total,candidate_inputs=candidate_n,complete_histogram=dict(summary))))
