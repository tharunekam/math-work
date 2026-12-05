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
    x=pow(q,-1,p)
    y=(q*x-1)//p
    if 2*(x+y)>p+q:
        x,y=p-x,q-y
    delta=q*x-p*y
    beta=len(bad)//p
    assert q-beta>len(bad)//(p-x+1) and q-beta-x>=y-1
    labels=[(e//q,perm[e]//p,e%q,perm[e]%p) for e in range(p*q)]
    cells={(a,b):e for e,(a,b,_,_) in enumerate(labels)}
    assert len(cells)==p*q
    root=min(range(p),key=lambda a:sum(cells[a,b] in bad for b in range(q)))
    good=lambda a,b:cells[a,b] not in bad
    center=next(b for b in range(q) if good(root,b) and sum(good(a,b) for a in range(p))>=x)
    aa=[root]+[a for a in range(p) if a!=root and good(a,center)][:x-1]
    seed=[cells[a,center] for a in aa]
    used={labels[e][2] for e in seed}
    leaves=[cells[root,b] for b in range(q) if good(root,b) and labels[cells[root,b]][2] not in used][:y-1]
    edges=seed+leaves
    physical=[(labels[e][0],p+labels[e][1]) for e in edges]
    tiles=[(labels[e][2],q+labels[e][3]) for e in edges]
    assert len(leaves)==y-1 and forest(physical) and forest(tiles) and abs(delta)==1
    return dict(p=p,q=q,x=x,y=y,bad=len(bad),delta=delta,edge_ids=edges)

def cap(p,q):
    x=pow(q,-1,p);y=(q*x-1)//p
    if 2*(x+y)>p+q:x,y=p-x,q-y
    last=0
    for b in range(p*q+1):
        if not(q-b//p>b//(p-x+1) and q-b//p-x>=y-1):break
        last=b
    return last

def main():
    rng=random.Random(364725)
    total=0; examples=[]
    for p in range(2,18):
        for q in range(p+1,33):
            if gcd(p,q)!=1:continue
            b=cap(p,q)
            for i in range(4):
                # Each row's positive labels and each column's negative labels
                # are independently permuted; each physical sector pair occurs once.
                slots=[list(range(q)) for _ in range(p)]
                neg=[list(range(p)) for _ in range(q)]
                for row in slots+neg:rng.shuffle(row)
                perm=[slots[a][pos]*p+neg[slots[a][pos]][a] for a in range(p) for pos in range(q)]
                bad=set(rng.sample(range(p*q),b)) if i else set(range(b))
                out=certificate(p,q,perm,bad);total+=1
                if (p,q) in ((8,13),(11,19),(13,21),(17,29)) and i==1:examples.append(out)
    print(json.dumps(dict(cases=total,examples=examples),indent=2))

if __name__=='__main__':
    main()
