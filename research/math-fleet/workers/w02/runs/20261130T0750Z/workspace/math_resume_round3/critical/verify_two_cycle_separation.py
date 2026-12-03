"""Construct four marked targets from the 12-vertex path example and check all edges."""
from itertools import combinations, permutations, product
import json

X, Y = tuple(range(5)), tuple(range(5,10))
U, V = 10, 11
BASE = set()
def pair(u,v):
    return tuple(sorted((u,v)))
for cycle in (X,Y):
    BASE.update(pair(cycle[i],cycle[(i+1)%5]) for i in range(5))
BASE.update((pair(X[0],U),pair(U,V),pair(V,Y[0])))
D = set(X+Y)


def dihedral(cycle):
    return [tuple(cycle[(j+s*i)%5] for i in range(5)) for j in range(5) for s in (-1,1)]


def target(move_x, move_y, swaps):
    rotations = [dihedral(X) if move_x else [X], dihedral(Y) if move_y else [Y]]
    host_neighbors = {U:X[0], V:Y[0]}
    images = {U:set(),V:set()}
    simultaneous_edges = set()
    permutations = [(0,1),(1,0)] if swaps else [(0,1)]
    for xs,ys in product(*rotations):
        for perm in permutations:
            def image(v):
                cycle = 0 if v in X else 1
                local = (xs if cycle==0 else ys)[v%5]%5
                return 5*perm[cycle]+local
            ui = (U,image(host_neighbors[U]))
            vj = (V,image(host_neighbors[V]))
            images[U].add(ui)
            images[V].add(vj)
            simultaneous_edges.add((ui,vj))
    states = [(v,None) for v in sorted(D)] + sorted(images[U])+sorted(images[V])
    ids = {s:i for i,s in enumerate(states)}
    edges = {pair(ids[(u,None)],ids[(v,None)]) for u,v in BASE if u in D and v in D}
    for state in images[U]|images[V]:
        edges.add(pair(ids[state],ids[(state[1],None)]))
    cross = {(ui,vj) for ui,vj in product(images[U],images[V]) if ui[1]!=vj[1]}
    edges.update(pair(ids[ui],ids[vj]) for ui,vj in cross)
    neighbors = {v:set() for v in range(len(states))}
    for u,v in edges:
        neighbors[u].add(v); neighbors[v].add(u)
    assert not any(neighbors[u]&neighbors[v] for u,v in edges)
    identity = [ids[(v,None)] if v in D else ids[(v,host_neighbors[v])] for v in range(12)]
    assert {(u,v) for u,v in combinations(range(12),2) if pair(identity[u],identity[v]) in edges} == BASE
    return states, edges, identity, len(cross-simultaneous_edges)


def check(name,mx,my,swaps):
    states,edges,identity,extra = target(mx,my,swaps)
    base = [0,1,0,1,2]*2+[1,2]
    colors = []
    for host,contact in states:
        if host in D:
            colors.append(base[host])
        elif not mx:
            colors.append(1 if host==U else (2 if base[contact]!=2 else 0))
        elif not my:
            colors.append(2 if host==V else (1 if base[contact]!=1 else 0))
        elif host==U:
            colors.append(1 if base[contact]!=1 else 0)
        else:
            colors.append(2 if base[contact]!=2 else 3)
    assert all(colors[u]!=colors[v] for u,v in edges)
    assert [colors[j] for j in identity]==base
    if mx and my:
        ua = [i for i,(h,v) in enumerate(states) if h==U and v in X]
        vb = [i for i,(h,v) in enumerate(states) if h==V and v in Y]
        assert len(ua)==len(vb)==5 and all(pair(a,b) in edges for a,b in product(ua,vb))
        assert all(pair(a,states.index((states[a][1],None))) in edges for a in ua+vb)
    return {"case":name, "vertices":len(states), "edges":len(edges),
            "used_colors":len(set(colors)), "extends_common_base":True,
            "patch_edges_absent_from_every_common_twist":extra}


if __name__=="__main__":
    cases=[("X only",True,False,False),("Y only",False,True,False),
           ("both independently",True,True,False),("both with interchange",True,True,True)]
    print(json.dumps([check(*row) for row in cases],indent=2))
