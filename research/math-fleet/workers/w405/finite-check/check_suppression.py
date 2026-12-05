"""Check every labelled bridgeless graph on at most seven vertices with
degree two at vertex 0 and degree three elsewhere. Verify path lifts even
when the original graph already contains a dyadic cycle."""
from collections import Counter
from itertools import combinations

def realizations(n):
    deg = [2]+[3]*(n-1)
    edges = set()
    def step(v):
        if v == n:
            yield frozenset(edges)
            return
        need = deg[v]
        available = [w for w in range(v+1,n) if deg[w] > 0]
        if not 0 <= need <= len(available):
            return
        for neighbors in combinations(available,need):
            for w in neighbors:
                deg[w] -= 1
                edges.add((v,w))
            yield from step(v+1)
            for w in neighbors:
                edges.remove((v,w))
                deg[w] += 1
    yield from step(0)

def paths(adj,s,t):
    def extend(path):
        if path[-1] == t:
            yield path
        else:
            for v in adj[path[-1]].difference(path):
                yield from extend(path+[v])
    yield from extend([s])

def adjacency(vertices,edges):
    a = {v:set() for v in vertices}
    for u,v in edges:
        a[u].add(v)
        a[v].add(u)
    return a

def connected(a):
    todo = [next(iter(a))]
    seen = set(todo)
    for u in todo:
        for v in a[u]-seen:
            seen.add(v)
            todo.append(v)
    return len(seen)==len(a)

def bridgeless(V,E):
    return connected(adjacency(V,E)) and all(connected(adjacency(V,E-{edge})) for edge in E)

def check(V,E,totals):
    if not bridgeless(V,E):
        return
    totals['eligible'] += 1
    a = adjacency(V,E)
    i,j = sorted(a[0])
    triangle = j in a[i]
    if triangle:
        x, = a[i]-{0,j}
        y, = a[j]-{0,i}
        if x==y or y in a[x]:
            cycle = [0,i,x,j] if x==y else [i,x,y,j]
            assert len(set(cycle))==4 and all(cycle[(h+1)%4] in a[u] for h,u in enumerate(cycle))
            totals['direct_four_cycle'] += 1
            return
        W = V-{0,i,j}
    else:
        x,y=i,j
        W = V-{0}
    J = {e for e in E if set(e)<=W}
    mark = tuple(sorted((x,y)))
    H = J|{mark}
    assert mark not in J and H-{mark}==J and len(W)<len(V)
    assert bridgeless(W,H) and all(len(v)==3 for v in adjacency(W,H).values())
    totals['triangle' if triangle else 'plain'] += 1
    for path in paths(adjacency(W,J),x,y):
        routes = [path+[j,i],path+[j,0,i]] if triangle else [path+[0]]
        for c in routes:
            assert len(c)==len(set(c)) and all(c[(h+1)%len(c)] in a[u] for h,u in enumerate(c))
            totals['verified_lifts'] += 1

totals=Counter()
for n in (3,5,7):
    for edges in realizations(n):
        totals['labelled_graphs'] += 1
        check(set(range(n)),edges,totals)
print(dict(sorted(totals.items())))

# A six-cycle with two extra chords supplies adjacent terminals x=3 and y=4.
# The three attached vertices 0,1,2 force the direct four-cycle case.
example = {(0,1),(0,2),(1,2),(1,3),(2,4),(3,4),(4,5),(5,6),(6,7),(7,8),
           (3,8),(5,7),(6,8)}
example_totals=Counter()
check(set(range(9)),example,example_totals)
assert example_totals == {'eligible':1,'direct_four_cycle':1}
print('nine_vertex_adjacent_terminal_example',dict(sorted(example_totals.items())))
