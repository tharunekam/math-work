"""Exhaust ternary host geometries using only pair intersections and absence of collinear shorts.

The first input is a signed-choice file for the necessary domains after fixed
native choices and incidence projection. The second file supplies the fixed
prefix, including the geometry being excluded. Both use rows
support-index, signed-ID, followed by thirteen (axis,total) pairs.
"""
from collections import namedtuple
from functools import lru_cache
from pathlib import Path
import json
import sys

N=2187
Host=namedtuple('Host','support ident space present nonshort shorts mask secants')
def field(x,y):
    z=0
    for power in (1,3,9,27,81,243,729):
        z+=power*((x%3+y%3)%3)
        x//=3;y//=3
    return z
opp=tuple(field(x,x) for x in range(N))
rep=tuple(min(x,y) for x,y in enumerate(opp))
@lru_cache(maxsize=220000)
def secant(x,y):
    return (1<<rep[field(x,y)]) | (1<<rep[field(x,opp[y])])
def load(path):
    output=[]
    for line in Path(path).read_text().splitlines():
        s,i,*raw=map(int,line.split())
        cells=list(zip(raw[::2],raw[1::2]))
        if len(cells)!=13 or len(set(d for d,_ in cells))!=13:raise ValueError('Incomplete signed host')
        axes=tuple(sorted(d for d,_ in cells)); q={d for d,t in cells if not t}
        for a,b in ((38,85),(119,1310),(314,1260),(423,460),(870,884)):
            if a in q or b in q:q.update([a,b])
        points=tuple(sorted(q)); ban=0
        for k,x in enumerate(points):
            for y in points[:k]:ban|=secant(x,y)
        output.append(Host(s,i,axes,sum(1<<d for d in axes),sum(1<<d for d,t in cells if t),points,
                           sum(1<<d for d in points),ban))
    return output

def exhaustive(all_options,fixed):
    raw=[{} for _ in range(36)]
    for h in all_options:
        raw[h.support].setdefault((h.space,h.nonshort),h)
    fixed_supports={h.support for h in fixed}
    if len(fixed_supports)!=len(fixed):raise ValueError('duplicate fixed support')
    prior=[]
    short=[1]; mask=2; unavailable=0;longs=0
    def geom(a,b):
        common=a.present&b.present
        return not (common&(common-1) or common&(a.nonshort|b.nonshort) or a.mask&b.nonshort or b.mask&a.nonshort)
    def apply(points,m,b,l,h):
        points=points.copy()
        for q in h.shorts:
            if not (m>>q)&1:
                for x in points:b|=secant(q,x)
                points.append(q);m|=1<<q
        if b&m:raise ValueError('bad partial cap')
        return points,m,b,l|h.nonshort
    def fits(h,mask,unavailable,longs):
        return not (h.mask&(unavailable|longs) or mask&(h.secants|h.nonshort) or h.mask&(h.secants|h.nonshort))
    for h in fixed:
        if not fits(h,mask,unavailable,longs) or not all(geom(h,b) for b in prior):raise ValueError('inconsistent original fixed choices')
        short,mask,unavailable,longs=apply(short,mask,unavailable,longs,h);prior.append(h)
    domains=[(i,[h for h in raw[i].values() if all(geom(h,b) for b in prior) and fits(h,mask,unavailable,longs)])
             for i in reversed(range(36)) if i not in fixed_supports]
    metrics={'nodes':0,'trials':0,'empty_domains':0,'max_fixed_hosts':len(fixed)}
    best=[]; chain=[]; solution=None
    def walk(pools,points,present,blocked,long):
        nonlocal best,solution
        metrics['nodes']+=1
        if len(chain)>len(best):best=chain.copy();metrics['max_fixed_hosts']=len(best)+len(fixed)
        if not pools:solution=chain.copy();return True
        where=min(range(len(pools)),key=lambda i:len(pools[i][1]))
        _,rows=pools[where]; other=pools[:where]+pools[where+1:]
        if not rows:metrics['empty_domains']+=1;return False
        for h in reversed(rows):
            metrics['trials']+=1
            pts,m,b,l=apply(points,present,blocked,long,h)
            future=[]
            for k,opts in other:
                permitted=[v for v in opts if geom(h,v) and fits(v,m,b,l)]
                if not permitted:metrics['empty_domains']+=1;break
                future.append((k,permitted))
            else:
                chain.append((h.support,h.ident))
                if walk(future,pts,m,b,l):return True
                chain.pop()
        return False
    sat=walk(domains,short,mask,unavailable,longs)
    return {'found':sat,'exhaustive':not sat,'prefix':[(h.support,h.ident)for h in fixed],
            'required_domains':[(s,len(d)) for s,d in domains],'metrics':metrics,'best_extension':best,'solution':solution}

if __name__=='__main__':
    print(json.dumps(exhaustive(load(sys.argv[1]),load(sys.argv[2])),separators=(',',':')))
