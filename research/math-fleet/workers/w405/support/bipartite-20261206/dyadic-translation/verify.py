#!/usr/bin/env python3
"""Independent finite tests of the explicit 16-cycle and balanced-cycle counts."""
from collections import Counter
from itertools import combinations, product
from math import comb
import json
import hashlib
import sys

# Entries alternate between the left and right side of the universal graph.
COORDS = [(0,0),(0,0),(-1,0),(-1,0),(-2,0),(-2,0),(-3,0),(-3,1),
          (-3,1),(-3,2),(-3,2),(-2,2),(-2,1),(-1,1),(-1,1),(0,1)]

def norm(u,v): return max(abs(u),abs(v),abs(u+v))

def group(moduli):
    points = list(product(*(range(n) for n in moduli)))
    ids = {x:i for i,x in enumerate(points)}
    add = [[ids[tuple((a+b)%m for a,b,m in zip(x,y,moduli))] for y in points] for x in points]
    neg = [ids[tuple(-a%m for a,m in zip(x,moduli))] for x in points]
    return points, add, neg

def graph(add,neg,offsets):
    n = len(add)
    return [[(n+add[x][s],i) for i,s in enumerate(offsets)] for x in range(n)] + \
           [[(add[x][neg[s]],i) for i,s in enumerate(offsets)] for x in range(n)]

def cycles_at_zero(adj,length):
    """Enumerate actual simple cycles rooted at L_0, once per orientation."""
    def dfs(path,mask,labels):
        if len(path)==length:
            for y,s in adj[path[-1]]:
                if y==0: yield labels+(s,)
            return
        for y,s in adj[path[-1]]:
            if not mask>>y&1:
                yield from dfs(path+(y,),mask|1<<y,labels+(s,))
    return dfs((0,),1,())

def is_balanced(labels): return sorted(labels[::2])==sorted(labels[1::2])

def cycle_counts(adj,length,d):
    count=0; edges=Counter()
    for labels in cycles_at_zero(adj,length):
        if is_balanced(labels):
            count+=1; edges[labels[0]]+=1; edges[labels[-1]]+=1
    assert count%2==0 and all(v%2==0 for v in edges.values())
    return count//2,[edges[i]//2 for i in range(d)]

def main():
    diam=max(norm(u-a,v-b) for side in (0,1) for u,v in COORDS[side::2] for a,b in COORDS[side::2])
    assert diam==3 and all(len(set(COORDS[s::2]))==8 for s in (0,1))
    off=[]
    for i,(x,y) in enumerate(zip(COORDS,COORDS[1:]+COORDS[:1])):
        if i%2: x,y=y,x
        off.append((y[0]-x[0],y[1]-x[1]))
    assert Counter(off)=={(0,0):6,(1,0):6,(0,1):4}
    groups=[(n,) for n in range(3,41)]+[(2,2),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(3,3),(3,4),(3,5),(3,6),(4,4),(4,5),(5,5)]
    tested=good=translations=0; counts=Counter(); records=[]
    relations=[(u,v) for u in range(-4,5) for v in range(-4,5) if (u or v) and norm(u,v)<=4]
    for moduli in groups:
        points,add,neg=group(moduli); n=len(points); ids={x:i for i,x in enumerate(points)}
        for a,b in combinations(range(1,n),2):
            tested+=1
            def coord(u,v): return ids[tuple((u*x+v*y)%m for x,y,m in zip(points[a],points[b],moduli))]
            if any(coord(u,v)==0 for u,v in relations): continue
            good+=1; assert n>=19
            adj=graph(add,neg,(0,a,b))
            assert not any(cycles_at_zero(adj,4)) and not any(cycles_at_zero(adj,8))
            p=[coord(u,v) for u,v in COORDS]
            coverage=Counter()
            for t in range(n):
                cyc=[add[t][x]+(i%2)*n for i,x in enumerate(p)]
                assert len(set(cyc))==16
                for x,y in zip(cyc,cyc[1:]+cyc[:1]):
                    assert any(z==y for z,_ in adj[x])
                    coverage[tuple(sorted((x,y)))]+=1
                translations+=1
            for x in range(n):
                for y,i in adj[x]: assert coverage[x,y]==[6,6,4][i]
        # Deterministic sample: first 8 Sidon sets at each size (4..6).
        # Exhaustive *cycle* enumeration for every sampled graph, not exhaustive sets.
        for d in range(4,7):
            if n<d*(d-1)+1: continue
            samples=0
            for rest in combinations(range(1,n),d-1):
                S=(0,)+rest
                diffs=[add[x][neg[y]] for x in S for y in S if x!=y]
                if len(set(diffs))!=d*(d-1): continue
                adj=graph(add,neg,S)
                assert not any(cycles_at_zero(adj,4))
                c6,e6=cycle_counts(adj,6,d)
                c8,e8=cycle_counts(adj,8,d)
                assert (c6,e6)==(3*comb(d,3),[2*comb(d-1,2)]*d)
                assert (c8,e8)==(24*comb(d,4),[12*comb(d-1,3)]*d)
                counts[d]+=1;samples+=1
                records.append({'group':moduli,'offsets':[points[x] for x in S],'balanced_C6_at_L0':c6,'balanced_C8_at_L0':c8})
                if samples==8: break
    report={'group_presentations':len(groups),'offset_pairs':tested,'no_C4_C8_pairs':good,'checked_translated_C16':translations,'diameter':diam,'balanced_count_sample_sizes':dict(counts),'samples_sha256':hashlib.sha256(json.dumps(records,separators=(',',':')).encode()).hexdigest()}
    if '--details' in sys.argv: report['samples']=records
    print(json.dumps(report,separators=(',',':')))

if __name__=='__main__': main()
