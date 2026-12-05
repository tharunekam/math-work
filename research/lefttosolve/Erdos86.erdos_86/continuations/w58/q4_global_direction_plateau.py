"""Reverse whole-direction search from every 24-edge Q4 optimum."""
from collections import Counter, deque
import json
import q4_empty_direction_moves as q

def all_maxima():
    # Every square has exactly one missing edge. The eight missing edges
    # constitute a perfect matching because two incident edges share a square.
    available=(1<<16)-1
    full=(1<<32)-1
    result=set()
    def visit(vertices,missing):
        if not vertices:
            if all((missing&f).bit_count()==1 for f in q.FACES):result.add(full^missing)
            return
        u=(vertices&-vertices).bit_length()-1
        for i in range(4):
            v=u^(1<<i)
            if vertices>>v&1:
                k=q.ID[min(u,v),i]
                visit(vertices^(1<<u)^(1<<v),missing|(1<<k))
    visit(available,0)
    assert len(result)==8
    return result

def reverse_distances(allow_empty):
    dist={g:0 for g in all_maxima()}
    queue=deque(dist)
    while queue:
        g=queue.popleft()
        for _,h in q.neighbors(g):
            if h in dist or h.bit_count()>g.bit_count():continue
            if not allow_empty and q.empties(h):continue
            dist[h]=dist[g]+1
            queue.append(h)
    return dist

starts=q.starts()
result={}
for allow in (False,True):
    d=reverse_distances(allow)
    ds=Counter()
    for g in starts:
        # Initial graph can be empty even in the covered-after-first search.
        ds[min((1+d[h] for _,h in q.neighbors(g) if h in d),default=-1)]+=1
    result['unrestricted_intermediate' if allow else 'covered_after_first']={
        'visited_by_edge_count':dict(sorted(Counter(g.bit_count() for g in d).items())),
        'forced_empty_initial_distance_to_24':dict(sorted(ds.items()))}
print(json.dumps(result,indent=2))

