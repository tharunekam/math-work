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

def select_seed(p,q,records,good):
    by_b=defaultdict(lambda:defaultdict(list))
    for e in good:
        a,b,_,_=records[e]
        by_b[b][a].append(e)
    for groups in by_b.values():
        if len(groups)>=3:
            return [edges[0] for edges in list(groups.values())[:3]],"star"
    splits= [(b,sorted(groups.values(),key=len)) for b,groups in by_b.items() if len(groups)==2]
    for i,(b,pair_b) in enumerate(splits):
        for d,pair_d in splits[i+1:]:
            types={records[group[0]][0] for group in pair_b+pair_d}
            if len(types)!=3:
                continue
            choices=(pair_b[0],pair_d[0],pair_b[1],pair_d[1])
            def search(k,edges):
                if k==4: return edges
                for e in choices[k]:
                    new=edges+[e]
                    if forest([(records[t][2],q+records[t][3]) for t in new]):
                        found=search(k+1,new)
                        if found is not None: return found
                return None
            seed=search(0,[])
            if seed is not None:
                return seed,"path"
    raise ValueError("no simultaneous seed")

def limit(p,q,delta):
    r=q%p
    r2=2*q%p
    return min(p-7,min(r,p-r)-1,min(r2,p-r2)-1,r-2,p+delta-9)

def certificate(p,q,perm,bad):
    y=(3*q+p//2)//p
    delta=3*q-p*y
    assert p>=10 and abs(delta)==1 and len(bad)<=limit(p,q,delta)
    records=[(e//q,perm[e]//p,e%q,perm[e]%p) for e in range(p*q)]
    good=[e for e in range(p*q) if e not in bad]
    seed,kind=select_seed(p,q,records,good)
    aa={records[e][0] for e in seed}
    bb={records[e][1] for e in seed}
    occupied={records[e][2] for e in seed}
    assert len(aa)==3 and 1<=len(bb)<=2
    adj=defaultdict(dict)
    for e in good:
        a,b,pos,_=records[e]
        if a in aa and b not in bb and pos not in occupied:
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
    for pos in adj: augment(pos,set())
    assert len(mate)>=y-len(bb)
    edges=seed+list(mate.values())[:y-len(bb)]
    scat=[(records[e][0],p+records[e][1]) for e in edges]
    tile=[(records[e][2],q+records[e][3]) for e in edges]
    assert forest(scat) and forest(tile) and len(edges)==y+2
    assert len({b for _,b in scat})==y and len({a for a,_ in scat})==3
    return dict(p=p,q=q,delta=delta,bad=len(bad),seed=kind,sector_edges=scat,tile_edges=tile,edge_ids=edges)

def main():
    rng=random.Random(364725)
    counts=defaultdict(int)
    sample=[]
    for p in range(10,30):
        for q in range(p+1,48):
            if (3*q)%p not in (1,p-1): continue
            delta=1 if (3*q)%p==1 else -1
            b=limit(p,q,delta)
            if b<0: continue
            for i in range(10):
                perm=list(range(p*q))
                if i%2:
                    rng.shuffle(perm)
                else:
                    # Preserve interval-block neighbours but scramble the
                    # sheet occurrence labels independently within each sector.
                    for a in range(p):
                        chunk=perm[a*q:(a+1)*q]
                        rng.shuffle(chunk)
                        perm[a*q:(a+1)*q]=chunk
                    relabel=[]
                    for j in range(q):
                        chunk=list(range(j*p,(j+1)*p))
                        rng.shuffle(chunk)
                        relabel+=chunk
                    perm=[relabel[v] for v in perm]
                bad=set(rng.sample(range(p*q),b))
                cert=certificate(p,q,perm,bad)
                counts[cert["seed"]]+=1
                if (p,q) in ((10,13),(11,15),(13,17),(16,21),(17,23)) and i==2: sample.append(cert)
    print(json.dumps(dict(cases=dict(counts),examples=sample),indent=2))

if __name__=='__main__':
    main()
