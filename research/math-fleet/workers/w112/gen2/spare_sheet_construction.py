"""Construct the auxiliary signed manifolds and verify their physical unit minor."""
from collections import defaultdict, deque
from itertools import combinations
from math import comb
from onepoint_replay import determinant


def boundary(simplex):
    return [(simplex[:i]+simplex[i+1:], (-1)**i) for i in range(len(simplex))]


def inc(facets):
    rows = defaultdict(list)
    for i,t in enumerate(facets):
        for r, sign in boundary(t):
            rows[r].append((i,sign))
    return rows


def oriented_tree(facets, old_vertices):
    table = inc(facets)
    graph = [[] for _ in facets]
    boundary_rows = {}
    for r, items in table.items():
        if max(r) < old_vertices:
            boundary_rows[r] = items
            continue
        assert len(items) == 2, (r,items)
        (a,s),(b,t) = items
        graph[a].append((b,-s*t,r))
        graph[b].append((a,-s*t,r))
    orient = {0:1}
    parent = {}
    queue = deque([0])
    while queue:
        a = queue.popleft()
        for b,sign,r in graph[a]:
            expected = sign*orient[a]
            if b not in orient:
                orient[b] = expected
                parent[b] = r
                queue.append(b)
            assert orient[b] == expected
    assert len(orient) == len(facets)
    values = {r:sum(sign*orient[i] for i,sign in items) for r,items in boundary_rows.items()}
    return list(parent.values()), {r:c for r,c in values.items() if c}


def sphere_holes(n, q, first):
    vertices = tuple(range(first,first+n+2))
    sphere = {f for f,_ in boundary(vertices)}
    chosen = [min(sphere)]
    nex = first+n+2
    for _ in range(1,q):
        chamber = min(sphere-set(chosen))
        old = chamber
        for v in old:
            sphere.remove(chamber)
            children = {tuple(sorted(face+(nex,))) for face,_ in boundary(chamber)}
            sphere.update(children)
            chamber = tuple(sorted(tuple(w for w in chamber if w!=v)+(nex,)))
            assert chamber in children
            nex += 1
        chosen.append(chamber)
    assert len(set().union(*(set(f) for f in chosen))) == (n+1)*q
    assert nex-first == (n+1)*q+1
    return sorted(sphere-set(chosen)), chosen, nex


def collar(outer, hole):
    # A single vertex bijection on the full boundary, so all shared-side triangulations agree.
    cells = []
    for omitted in range(len(outer)):
        low = outer[:omitted]+outer[omitted+1:]
        high = hole[:omitted]+hole[omitted+1:]
        for i in range(len(low)):
            cells.append(tuple(sorted(low[:i+1]+high[i:])))
    return cells


def add_cycle(n, w, terms, first):
    core, holes, next_label = sphere_holes(n,len(terms),first)
    # Track the relative sign of each private boundary using only the central sphere.
    ctable = inc(core)
    adj = [[] for _ in core]
    for r,items in ctable.items():
        if len(items)==2:
            (a,s),(b,t) = items
            adj[a].append((b,-s*t))
            adj[b].append((a,-s*t))
        else:
            assert len(items)==1
    orientation = {0:1}
    queue = deque([0])
    while queue:
        a=queue.popleft()
        for b,change in adj[a]:
            if b not in orientation:
                orientation[b]=orientation[a]*change
                queue.append(b)
            assert orientation[b]==orientation[a]*change
    assert len(orientation)==len(core)
    facets = list(core)
    target = defaultdict(int)
    for (outer,sign), hole in zip(terms,holes):
        test, face_sign = boundary(hole)[0]
        [(facet,entry)] = ctable[test]
        boundary_sign = orientation[facet]*entry*face_sign
        mapped = list(hole)
        if boundary_sign != sign:
            mapped[0],mapped[1]=mapped[1],mapped[0]
        facets.extend(collar(outer,tuple(mapped)))
        for face,coef in boundary(outer):
            target[face] += sign*coef
    assert len(facets)==len(set(facets))
    tree, actual = oriented_tree(facets,w)
    target={r:x for r,x in target.items() if x}
    assert actual == target, (actual,target)
    return facets, tree, next_label


def demonstrate(n):
    # Use an old simplex on 0..n. Its input may already have arbitrarily many
    # lower-dimensional faces on the eventual full ground, for example a pendant path.
    w=n+2
    old=tuple(range(n+1))
    basis=[(0,)+r for r in combinations(range(1,w),n)]
    assert basis[0]==old
    words=[[(basis[1],1)]*2+[(basis[2],-1)],
           [(basis[1],-1)]*3+[(basis[2],1)]*2]
    words.extend([[(f,1)] for f in basis[3:]])
    tops=[old]
    tree_rows=[]
    next_label=w
    for word in words:
        cells,selected,next_label=add_cycle(n,w,word,next_label)
        tree_rows.extend(selected)
        tops.extend(cells)
    cone_rows=[f[1:] for f in basis]
    selected=tree_rows+cone_rows
    assert len(tops)==len(set(tops))==len(selected)==len(set(selected))
    table=inc(tops)
    reduced=[[sum(s*dict(boundary(f)).get(r,0) for f,s in word)
             for word in [[(old,1)]]+words] for r in cone_rows]
    reduced_det=determinant(reduced)
    assert abs(reduced_det)==1
    physical_rows=[dict(table[r]) for r in selected]
    direct=determinant([[row.get(j,0) for j in range(len(tops))] for row in physical_rows])
    assert abs(direct)==1
    apex=next_label
    m=apex+1
    n_top=comb(m-1,n)
    assert all(apex not in f for f in tops)
    # Unselected cone coordinates get exactly one diagonal apex simplex.
    if n==2:
        extra={r+(apex,) for r in combinations(range(apex),n) if r not in set(selected)}
        assert not (set(tops)&extra) and len(set(tops)|extra)==n_top
    return dict(dimension=n, vertices=m, old_top_support=w-1,
                auxiliary_sheet_sizes=[len(w) for w in words],
                physical_square=len(tops), internal_tree_rows=len(tree_rows),
                reduced_determinant=reduced_det, direct_determinant=direct,
                final_top_faces=n_top)


if __name__=="__main__":
    for dimension in (2,3,4):
        print(demonstrate(dimension))
