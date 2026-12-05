"""Verify projected old colorings directly from their 455 triple signs, with bit sets."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

vertices = tuple(range(1,16))
pairs = list(combinations(vertices,2))
triples = list(combinations(vertices,3))
pb = {p:1<<(104-i) for i,p in enumerate(pairs)}
tb = {t:1<<(454-i) for i,t in enumerate(triples)}
pins = ((6,7,8,1),(7,8,9,0),(6,7,9,0),(6,8,9,0),(4,5,6,0),(7,10,11,0),(5,7,9,0))
masks = {k:[(s,sum(tb[t] for t in combinations(s,3))) for s in combinations(vertices,k)]
         for k in (3,4,5,6)}
packets = [tuple(tb[t] for t in combinations(s,3)) for s,_ in masks[4]]
packet_edges = [(tb[a,b,c], pb[a,b],pb[a,c],pb[b,c]) for a,b,c in triples]
joined_sets = [(h,[(tb[x,y,h],pb[x,y]) for x,y in combinations(range(1,h),2)],
                [(tb[u,v,w]|tb[v,w,h],pb[u,v]) for u,v,w in combinations(range(1,h),3)],
                [pb[x,h] for x in range(1,h)]) for h in vertices]


def distance(adj,start,end):
    radius=0
    seen=front=start
    while front:
        if front & end:
            return radius
        new=0
        while front:
            v=front & -front
            front ^= v
            new |= adj[v]
        front = new & ~seen
        seen |= new
        radius += 1
    return None


def verify(entry):
    g=int(entry['orientation'],16)
    assert 0<=g<1<<455
    side=entry['omitted']
    assert side in (0,15)
    for a,b,c,v in pins:
        t=(a,b,c) if side==0 else (15-c,15-b,15-a)
        assert bool(g & tb[t])==v
    for row in packets:
        values=[bool(g & t) for t in row]
        assert sum(a!=b for a,b in zip(values,values[1:]))<=1
    arms={}
    trigger=terminal=0
    for k in (3,4,5,6):
        for s,bits in masks[k]:
            color = True if g&bits==bits else (False if g&bits==0 else None)
            if color is None:
                continue
            assert k < (5 if color else 6)
            arms[color,k,s[0],s[-1]] = True
            if k==4 and color:
                terminal |= pb[s[:2]]
            if k==5 and not color:
                trigger |= pb[s[:2]]
    assert trigger
    assert all(not ((True,r,a,b) in arms and (False,s,a,b) in arms)
               for a,b in pairs for r,s in ((4,4),(3,5)))
    assert trigger==int(entry['forced_true'],16) and terminal==int(entry['forced_false'],16)
    adj={v:0 for v in pb.values()}
    for sign,a,b,c in packet_edges:
        if g & sign:
            adj[a] |= b
            adj[b] |= c
        else:
            adj[c] |= b
            adj[b] |= a
    pure=distance(adj,trigger,terminal)
    for h,fours,fives,threes in joined_sets:
        red=[p for sign,p in fours if g&sign]
        blue4=sum(p for sign,p in fours if not g&sign)
        blue5=0
        for signs,p in fives:
            if not g&signs:
                blue5 |= p
        for p in red:
            adj[p] |= blue4
        for p in threes:
            adj[p] |= blue5
    full=distance(adj,trigger,terminal)
    assert full is not None and full<=2
    return side,full,pure


def main(files):
    seen=set()
    hist=Counter()
    for name in files:
        for line in Path(name).read_text().splitlines():
            e=json.loads(line)
            sig=e['omitted'],e['forced_true'],e['forced_false']
            assert sig not in seen
            seen.add(sig)
            side,total,pure=verify(e)
            hist[f'{side}/distance-{total}/packet-{pure}']+=1
    print(json.dumps({'distinct_verified':len(seen),'histogram':hist},indent=2))

if __name__=='__main__':
    main(sys.argv[1:])
