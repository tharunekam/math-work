"""Exact exhaustive threshold search for an equilateral triangle plus a scaled,
rotated regular hexagon, also permitting deletion of vertices down to size 16.
Coordinates a+b*rho use rho=exp(pi*i/3), so rho^2=rho-1.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json


def add(x,y): return x[0]+y[0],x[1]+y[1]
def sub(x,y): return x[0]-y[0],x[1]-y[1]
def mul(x,y): return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]+x[1]*y[1]
def conj(x): return x[0]+x[1],-x[1]
def norm(x): return x[0]*x[0]+x[0]*x[1]+x[1]*x[1]
def scale(x,k): return x[0]*k,x[1]*k
def div(x,y): return scale(mul(x,conj(y)), Fraction(1,norm(y)))
def det(x,y): return x[0]*y[1]-x[1]*y[0]

A=((0,0),(1,0),(0,1))
U=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
DB=set(sub(x,y) for x in U for y in U if x!=y)


def orbit_key(t):
    return min(mul(q,z) for q in U for z in (t,conj(t)))


def overlaps(t):
    x={norm(add((1,0),mul(t,v))) for v in U}
    y={norm(add((1,0),scale(mul(t,v),2))) for v in U}
    return len(x&y)


def check(t):
    P=sorted({add(a,mul(t,b)) for a in A for b in U})
    n=len(P)
    D={(i,j):norm(sub(p,q)) for (i,p),(j,q) in combinations(enumerate(P),2)}
    bad={frozenset((i,j,k)) for i,j,k in combinations(range(n),3)
         if not det(sub(P[j],P[i]),sub(P[k],P[i]))}
    trial=Counter()
    best={}
    for size in range(16,n+1):
        palette_min=10**3
        for removed in combinations(range(n),n-size):
            lost=set(removed)
            if any(lost.isdisjoint(triple) for triple in bad): continue
            retained={d for pair,d in D.items() if lost.isdisjoint(pair)}
            palette_min=min(palette_min,len(retained))
            trial[size]+=1
        if trial[size]:best[size]=palette_min
    return {'t':list(map(str,t)),'size':n,'full_distance_count':len(set(D.values())),
        'full_collinear_triples':len(bad),'subsets_in_general_position':dict(trial),
        'smallest_distance_counts_in_general_position':best}


def run():
    # t* maps all oriented edge directions in A to those in U implicitly.
    mult=Counter(sub(u,scale(v,2)) for u in U for v in U)
    assert max(mult.values())<=2
    raw=set()
    for v,w in combinations(mult,2):
        d=sub(v,w)
        num=sub(mul(d,conj(v)),mul(conj(d),v))
        t=div(num,scale(d,3))
        if t!=(0,0):raw.add(orbit_key(t))
    parallel=lambda t:any(not det(u,mul(t,v)) for u in U for v in DB)
    generic=[t for t in sorted(raw) if not parallel(t)]
    hist=Counter(overlaps(t) for t in generic)
    cases=[check(t) for t in generic if overlaps(t)>=4]
    exceptional=sorted({orbit_key(div(u,v)) for u in U for v in DB})
    exceptions=[check(t) for t in exceptional]
    witnesses=[(row['t'],n,d) for row in cases+exceptions
               for n,d in row['smallest_distance_counts_in_general_position'].items() if d<n//2]
    return {'distinct_difference_vectors':len(mult),'representation_histogram':dict(Counter(mult.values())),
        'rational_parameter_orbits_from_projection_collisions':len(raw),
        'nonparallel_parameter_orbits':len(generic),'intersection_histogram':dict(hist),
        'generic_candidates_at_least_4_overlaps':cases,'parallel_collision_parameters':exceptions,
        'witnesses':witnesses}

if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
