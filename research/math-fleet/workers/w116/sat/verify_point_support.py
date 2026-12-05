"""Check each 15-point witness directly against the geometric statement."""
from itertools import combinations
from math import comb
from pathlib import Path
import json
folder=Path(__file__).resolve().parent
data=json.loads((folder/'point-support.json').read_text())
anchors=[(tuple(a['points']),a['sign']) for a in json.loads((folder/'w116.json').read_text())['anchors']]
for row in data:
    omitted=row['omitted']; points=tuple(x for x in range(16) if x!=omitted)
    mask=int(row['coloring'],16)
    def g(t):
        a,b,c=t
        return (mask >> (comb(c,3)+comb(b,2)+a))&1
    for t in combinations(points,4):
        a,b,c,d=map(g,combinations(t,3))
        assert (a==b==c) or (a==b and c==d) or (b==c==d)
    def mono(t,bit):return all(g(p)==bit for p in combinations(t,3))
    mn5=[t for t in combinations(points,5) if mono(t,0)]
    assert mn5 and not any(mono(t,1) for t in combinations(points,5))
    assert not any(mono(t,0) for t in combinations(points,6))
    assert all(g(t)==s for t,s in anchors if omitted not in t)
    flags={}
    for k in (3,4,5):
        for t in combinations(points,k):
            adj=[g(t[i:i+3]) for i in range(k-2)]
            if min(adj)==max(adj):flags.setdefault((t[0],t[-1]),set()).add((k,adj[0]))
    assert all(not({(4,0),(4,1)}<=v or {(5,0),(3,1)}<=v) for v in flags.values())
    row['false_five_witness']=mn5[0]
    print(omitted, list(mn5[0]))
(folder/'point-support.json').write_text(json.dumps(data,indent=2)+'\n')
