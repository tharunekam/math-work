from collections import deque
from itertools import combinations
from pathlib import Path
import json
root=Path(__file__).resolve().parent
n=15
def produce(table):
    signs=dict(zip(combinations(range(n),3),(s=='1' for s in table['orientation_signs_in_lexicographic_triple_order']),strict=True))
    def chain(points,value):
        return all(signs[p]==value for p in zip(points,points[1:],points[2:]))
    pairs=list(combinations(range(n),2))
    edges={p:{} for p in pairs}
    def edge(p,q,reason):
        if p!=q:edges[p].setdefault(q,reason)
    for (a,b,c),positive in signs.items():
        path=((b,c),(a,c),(a,b)) if positive else ((a,b),(a,c),(b,c))
        reason={'rule':'ordered-triple','triple':[a,b,c],'positive':positive}
        edge(path[0],path[1],reason);edge(path[1],path[2],reason)
    positive4={};negative5={}
    for size,polarity,out in [(4,True,positive4),(5,False,negative5)]:
        for pts in combinations(range(n),size):
            if chain(pts,polarity):out.setdefault(pts[-2:],pts)
    for a in range(n):
        triples=list(combinations(range(a+1,n),2))
        positive=[p for p in triples if signs[(a,)+p]]
        negative=[q for q in triples if not signs[(a,)+q]]
        for p in positive:
            for q in negative:
                edge(p,q,{'rule':'three-three','positive':[a,*p],'negative':[a,*q]})
        negative_quads=[(a,)+t for t in combinations(range(a+1,n),3) if chain((a,)+t,False)]
        for b in range(a+1,n):
            for q in negative_quads:edge((a,b),q[-2:],{'rule':'two-four','positive_two':[a,b],'negative_four':q})
    # Multi-source breadth-first search yields a shortest path among all seeds and terminals.
    prev={k:None for k in negative5};queue=deque(prev)
    end=None
    while queue:
        u=queue.popleft()
        if u in positive4:end=u;break
        for v,witness in edges[u].items():
            if v not in prev:prev[v]=(u,witness);queue.append(v)
    if end is None:raise RuntimeError('no reachability witness')
    start=end;steps=[]
    while prev[start] is not None:
        u,why=prev[start]; steps.append({'from':u,'to':start,**why});start=u
    return {'anchor':table['anchor'],'orientation_sha256':table['orientation_sha256'],'negative_five':negative5[start],'source_pair':start,'shortest_edge_count':len(steps),'edges':list(reversed(steps)),'terminal_pair':end,'positive_four':positive4[end],'negative_five_terminals':len(negative5),'positive_four_terminals':len(positive4),'distinct_directed_nonloop_edges':sum(map(len,edges.values()))}
if __name__=='__main__':
    tables=json.loads((root/'boundary15.json').read_text())['results']
    items=[produce(t) for t in tables]
    (root/'boundary-paths.json').write_text(json.dumps(items,indent=2)+'\n')
    print(json.dumps(items))
