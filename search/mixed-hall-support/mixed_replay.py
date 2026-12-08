"""Independent set/BFS replay of strict mixed weighted Hall obstruction."""
import json
from collections import deque
from itertools import combinations

MASK = 4970
PATH = [(0,33,1),(2,34,1),(8,33,1),(10,34,1),(4,31,1),(34,0,1),(34,8,1),(33,4,1),(31,2,1),(32,10,0),(32,11,0),(32,12,1),(4,14,1),(5,10,1),(5,3,0),(5,6,1),(1,3,1),(0,7,1),(1,9,0),(1,11,1),(2,9,0),(2,15,1),(3,8,0),(3,9,1),(3,5,1),(8,1,1)]
V=set(range(35)); ACTIVE=set(range(16))|set(range(31,35))

def graph(edges):
    a=[[set() for _ in V] for _ in range(2)]
    for p,l in edges:
        a[0][p].add(l); a[1][l].add(p)
    return a

def reach(a,s,v,k):
    seen={(s,v)}; q=deque([(s,v,0)])
    while q:
        t,u,d=q.popleft()
        if d==k: continue
        for w in a[t][u]:
            if (1-t,w) not in seen:
                seen.add((1-t,w)); q.append((1-t,w,d+1))
    return {w for t,w in seen if t==(s+k)%2}

def choices(edges,forb):
    a=graph(edges); room=[{u for u in ACTIVE if len(a[s][u])<3} for s in range(2)]
    return {(p,l) for p in room[0] for l in room[1] if (p,l) not in forb and l not in reach(a,0,p,7)}

def subsets(a):
    return (c for k in range(1,len(a)+1) for c in combinations(a,k))

edges={(20,26)}; forb=set()
for i in range(2): edges.update([(20,24+i),(21+i,26)])
for i in range(4): edges.update([(16+i,24+i//2),(21+i//2,27+i)])
for i in range(8): edges.update([(16+i//2,16+i),(23+i,27+i//2)])
for i in range(16): edges.update([(i,16+i//2),(23+i//2,i)])
for i in range(4):
    for j in range(4): (edges if MASK>>(4*i+j)&1 else forb).add((31+i,31+j))
for p,l,yes in PATH:
    assert (p,l) in choices(edges,forb)
    (edges if yes else forb).add((p,l))
a=graph(edges); opt=graph(choices(edges,forb)); over=graph(edges|choices(edges,forb))
assert max(len(r) for side in a for r in side)<=3
for p,l in edges: assert l not in reach(graph(edges-{(p,l)}),0,p,7)
checks=0; mixed=[]
for s in range(2):
    for v in sorted(V):
        assert len(reach(over,s,v,4))>=31
        if v in ACTIVE and len(a[s][v])<3:
            c=opt[s][v]; assert bool(c&set(range(8)))+bool(c&set(range(8,16)))+min(3,len(c&set(range(31,35))))>=3-len(a[s][v])
        K=reach(a,s,v,2)-{v}; banned=K|{v}
        fronts=[(f'child:{y}',4,reach(over,s,y,2)-banned) for y in sorted(K)]
        for group in subsets(fronts):
            assert len(set.union(*(g[2] for g in group)))>=4*len(group)
            checks+=1
        groups=fronts.copy()
        def domain(Y): return set().union(*(reach(over,s,y,2) for y in Y-banned))-banned
        for l in sorted(a[s][v]):
            m=3-len(a[1-s][l])
            if m: groups.append((f'line:{l}',5*m,domain(over[1-s][l])))
        m=3-len(a[s][v])
        if m: groups.append(('unseen_lines',10*m,domain(set().union(*(over[1-s][l] for l in over[s][v]-a[s][v])))))
        assert sum(g[1] for g in groups)==30-len(K) and len(groups)<=6
        for group in subsets(groups):
            union=set.union(*(g[2] for g in group)); demand=sum(g[1] for g in group)
            if len(union)<demand: mixed.append({'side':s,'center':v,'known':sorted(K),'groups':[{'label':g[0],'demand':g[1],'domain':sorted(g[2])} for g in group],'union':sorted(union),'demand':demand})
assert mixed
r=next(x for x in mixed if x['side']==0 and x['center']==8 and [g['label'] for g in x['groups']]==['child:0','child:18','child:23','child:32','line:1'])
print(json.dumps({'mask':MASK,'prefix_decisions':len(PATH),'marked_edges':len(edges),'candidate_edges':len(choices(edges,forb)),'radius_tests':70,'partial_hall_subsets_passed':checks,'mixed_violations':len(mixed),'witness':r},indent=2))
