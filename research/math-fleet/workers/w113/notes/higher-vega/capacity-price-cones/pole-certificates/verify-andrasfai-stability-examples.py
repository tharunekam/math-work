"""Replay three exact stability obstructions. All endpoints and stationary points are rational."""
from fractions import Fraction as F
from itertools import combinations
import json

lo, hi = F(0), F(1, 20)
unit = (F(1), F(0))

def add(q, p):
    return tuple(a+b for a,b in zip(q,p))

def minus(q):
    return tuple(-a for a in q)

def product(p, q):
    return (p[0]*q[0], p[0]*q[1]+p[1]*q[0], p[1]*q[1])

def value(q,x):
    return sum(c*x**j for j,c in enumerate(q))

def clip(interval, p):
    l,r = interval
    a,b = p
    if b>0: l=max(l,-a/b)
    elif b<0: r=min(r,-a/b)
    elif a<0: return None
    return (l,r) if l<=r else None

def graph(n, differences):
    return [(i,j) for i,j in combinations(range(n),2) if j-i in differences]

def class_edges(cls):
    return [(i,j) for i,j in combinations(range(len(cls)),2) if (cls[i]-cls[j]) % 5 in (1,4)]

def minimum_interval(weights,edges,answer,known):
    n=len(weights)
    assert tuple(map(sum,zip(*weights))) == unit
    assert all(min(value(p,lo),value(p,hi))>=0 for p in weights)
    admissible=0
    seen=False
    for pivot in range(n):
        for mask in range(1<<n):
            if mask>>pivot & 1: continue
            selected=[p if (mask>>i)&1 else (F(0),F(0)) for i,p in enumerate(weights)]
            z=tuple(map(sum,zip(*selected)))
            selected[pivot]=add((F(1,2),F(0)),minus(z))
            interval=clip((lo,hi),selected[pivot])
            if interval: interval=clip(interval,add(weights[pivot],minus(selected[pivot])))
            if not interval: continue
            admissible+=1
            q=(F(0),F(0),F(0))
            for i,j in edges:
                q=add(q,product(selected[i],selected[j]))
            delta=add(q,minus(answer)); l,r=interval
            relevant=[l,r]
            if delta[2]>0:
                turn=-delta[1]/(2*delta[2])
                if l<turn<r: relevant.append(turn)
            assert min(value(delta,x) for x in relevant)>=0, (pivot,mask,interval,delta)
            if (pivot,mask)==known:
                assert interval==(lo,hi) and not any(delta)
                seen=True
    assert seen
    return {"feasible_endpoint_intervals":admissible,"one_full_interval_minimizer":list(known),
            "minimum_coefficients":[str(x) for x in answer]}

T=(F(0),F(1)); A=(F(1,5),F(0)); plus=(F(1,5),F(1)); small=(F(1,5),F(-1))
cycle=graph(5,{1,4})
# Eight-cycle with four opposite chords; the first five sites induce a C5.
eight=graph(8,{1,4,7})
a=(F(1,5),F(-3,5))
wagner=minimum_interval([a]*5+[T]*3,eight,(F(1,50),-F(3,25),F(17,25)),(1,105))

# Original two adjacent classes split into masses t and 1/5-t.
cls=[0,0,1,1,2,3,4]
broken=[e for e in class_edges(cls) if e!=(1,3)]
ws=[small,T,small,T,A,A,A]
target=(F(1,50),F(0),F(-1))
missing=minimum_interval(ws,broken,target,(0,46))
rows=[frozenset((b if i==a else a) for a,b in broken if i in (a,b)) for i in range(7)]
assert len(set(rows))==7
imbalance=minimum_interval([plus,small,A,A,A],cycle,(F(1,50),-F(1,5),F(0)),(2,9))
print(json.dumps({"parameter_range":["0","1/20"],"F3_vertex_deletion":wagner,
                  "C5_single_missing_edge":missing,"C5_unequal_classes":imbalance},indent=2))
