#!/usr/bin/env python3
"""Select simultaneous trees in physical sectors and normalized tile interfaces."""
from math import gcd
from collections import defaultdict
import json
import random

def forest(edges):
    parent={}
    def root(t):
        parent.setdefault(t,t)
        while parent[t]!=t:
            parent[t]=parent[parent[t]]
            t=parent[t]
        return t
    for i,j in edges:
        a,b=root(i),root(j)
        if a==b: return False
        parent[a]=b
    return True

def certificate(p,q,perm,bad):
    y=(2*q+p//2)//p
    delta=2*q-p*y
    assert p>=5 and abs(delta)==1 and len(bad)<=p+delta-3
    records=[(e//q,perm[e]//p,e%q,perm[e]%p) for e in range(p*q)]
    good=[e for e in range(p*q) if e not in bad]
    by_b=defaultdict(dict)
    for e in good:
        a,b,_,_=records[e]
        by_b[b].setdefault(a,e)
    target,ds=next((b,ds) for b,ds in by_b.items() if len(ds)>1)
    pair=list(ds.values())[:2]
    aa={records[e][0] for e in pair}
    occupied={records[e][2] for e in pair}
    adj=defaultdict(dict)
    for e in good:
        a,b,pos,_=records[e]
        if a in aa and b!=target and pos not in occupied:
            adj[pos].setdefault(b,e)
    mate={}
    def augment(pos,seen):
        for b,e in adj[pos].items():
            if b in seen: continue
            seen.add(b)
            if b not in mate or augment(records[mate[b]][2],seen):
                mate[b]=e
                return True
        return False
    for pos in adj:
        augment(pos,set())
    assert len(mate)>=y-1
    edges=pair+list(mate.values())[:y-1]
    physical=[(records[e][0],p+records[e][1]) for e in edges]
    normalized=[(records[e][2],q+records[e][3]) for e in edges]
    assert forest(physical) and forest(normalized) and len(edges)==y+1
    assert len({j for _,j in physical})==y
    assert len({i for i,_ in physical})==2
    # Tree incidence adjugates are all ±1 relative to a coherent orientation.
    assert 2*q-p*y in (-1,1)
    return dict(p=p,q=q,delta=delta,initial_bad=len(bad),sector_tree=physical,tile_forest=normalized,selected_edge_ids=edges)

def main():
    rng=random.Random(364725)
    checked=0
    sample=[]
    for p in range(5,22,2):
        for q in range(p+1,36):
            if gcd(p,q)!=1 or (2*q)%p not in (1,p-1): continue
            delta=1 if (2*q)%p==1 else -1
            bad_count=p+delta-3
            perm=list(range(p*q))
            for it in range(10):
                if it: rng.shuffle(perm)
                patterns=[set(range(bad_count)),set(rng.sample(range(p*q),bad_count))]
                for j,bad in enumerate(patterns):
                    out=certificate(p,q,perm,bad)
                    checked+=1
                    if (p,q) in ((5,7),(5,8),(7,10),(9,14)) and (it,j)==(2,1):
                        sample.append(out)
    print(json.dumps(dict(simultaneous_certificates=checked,examples=sample),indent=2))

if __name__=='__main__':
    main()
