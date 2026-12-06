"""Root every edge of each registered model and record the excess incidence.

Compute graph distances from an edge by exploring both branches through
depth four. Preconditions tree cardinalities and partition sizes are
assertions; the model list is used only for positive test cases.
"""
from collections import Counter
import json
from pathlib import Path
from excess_partition import canonical

def tree(adj, start, forbidden):
    seen = {start, forbidden}
    levels = [[start]]
    for _ in range(4):
        layer = []
        for x in levels[-1]:
            nxt = sorted(adj[x] - seen)
            assert len(nxt) == 2
            seen.update(nxt)
            layer.extend(nxt)
        levels.append(layer)
    return levels

def survey(models):
    result = []
    for m in models:
        adj = [set() for _ in range(70)]
        for x in range(35):
            for y in [x, m['b'][x], m['c'][x]]:
                adj[x].add(35+y)
                adj[35+y].add(x)
        assert all(len(z)==3 for z in adj)
        cases=[]
        for x in range(35):
            for y in sorted(adj[x]):
                A, B = tree(adj,x,y),tree(adj,y,x)
                covered = {w for a in A+B for w in a}
                assert len(covered)==62
                ap=sorted(set(range(35))-covered); bl=sorted(set(range(35,70))-covered)
                assert len(ap)==len(bl)==4
                mask=sum(1<<(4*i+j) for i,v in enumerate(ap) for j,w in enumerate(bl) if w in adj[v])
                mask_t=sum(1<<(4*j+i) for i,v in enumerate(ap) for j,w in enumerate(bl) if w in adj[v])
                cases.append({'x':x,'y':y-35,'mask':canonical(mask),'transpose_mask':canonical(mask_t)})
        result.append({'t':m['t'],'rooted_incidences':cases,
                       'frequencies':dict(sorted(Counter(z['mask'] for z in cases).items()))})
    return result

if __name__=='__main__':
    out=Path(__file__).resolve().parent
    data=survey(json.loads((out.parent/'models/models.json').read_text())['models'])
    (out/'rooted-models.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    print([(m['t'],m['frequencies']) for m in data])
