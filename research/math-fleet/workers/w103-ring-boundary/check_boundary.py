"""Verify full ring lifts at q/2+1, against four-cycles on the actual vertex graph."""
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json

def check(p, f, name, full_graph):
    assert len(f)==p and set(f)==set(range(p)) and all(i!=j for i,j in enumerate(f))
    labels=list(product(range(2),range(p)))
    def adjacent(a,b):
        s,i=a
        t,j=b
        if s==t:return i!=j
        if s==0:return i==j or f[i]==j
        return i==j or f[j]==i
    class_neighbors={i:{j for j in labels if adjacent(i,j)} for i in labels}
    assert all(len(ns)==p+1 and i not in ns and all(i in class_neighbors[j] for j in ns) for i,ns in class_neighbors.items())
    rectangles=0
    for i,j in combinations(labels,2):
        for u,v in combinations(class_neighbors[i]&class_neighbors[j],2):
            rectangles+=1
            assert (i[0]!=j[0] and u[0]!=v[0]) or (i[1]!=j[1] and u[1]!=v[1])
            assert ((i[0]-j[0])*(u[0]-v[0])%2,(i[1]-j[1])*(u[1]-v[1])%p)!=(0,0)
    row={'p':p,'q':2*p,'order':4*p*p,'degree':p+1,'permutation':name,'class_rectangles':rectangles}
    if full_graph:
        vertices=list(product(labels,repeat=2))
        graph={}
        for a,x in vertices:
            graph[a,x]=[(b,((a[0]*b[0]-x[0])%2,(a[1]*b[1]-x[1])%p)) for b in class_neighbors[a]]
        seen=set()
        for v,ns in graph.items():
            assert v not in ns and len(set(ns))==p+1 and all(v in graph[w] for w in ns)
            for x,y in combinations(ns,2):
                pair=tuple(sorted((x,y)))
                assert pair not in seen,(v,pair)
                seen.add(pair)
        row['unordered_neighbor_pairs']=len(seen)
        row['expected_unordered_neighbor_pairs']=len(vertices)*p*(p+1)//2
        assert row['unordered_neighbor_pairs']==row['expected_unordered_neighbor_pairs']
    return row

rows=[]
for p in [3,5,7,11,13,17,19,23,29,31]:
    rows.append(check(p,[(i+1)%p for i in range(p)],'translation by one',p<=13))
    if p>=5:
        f=[1,2,0]+[j+delta for j,delta in []]
        for i in range(3,p,2):f.extend([i+1,i])
        rows.append(check(p,f,'one 3-cycle and transpositions',p<=11))
here=Path(__file__).resolve().parent
report={'example_count':len(rows),'tested_full_graphs':sum('unordered_neighbor_pairs' in r for r in rows),
        'class_rectangles':sum(r['class_rectangles'] for r in rows),
        'full_graph_neighbor_pairs':sum(r.get('unordered_neighbor_pairs',0) for r in rows),
        'program_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),'cases':rows}
(here/'boundary-examples.json').write_text(json.dumps(report,indent=2)+'\n')
print(report['example_count'],report['tested_full_graphs'],report['class_rectangles'],report['full_graph_neighbor_pairs'])
