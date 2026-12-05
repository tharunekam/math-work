"""Actual apex-avoiding signed trees for two bags on identical old vertices."""
from collections import defaultdict, deque
from itertools import combinations
from math import comb
import json
from onepoint_replay import determinant
from spare_sheet_construction import add_cycle, boundary, inc


def avoiding_tree(cells, old_size, apex):
    graph = [[] for _ in cells]
    for physical, hits in inc(cells).items():
        if max(physical) < old_size or apex in physical:
            continue
        assert len(hits) == 2
        (i, s), (j, t) = hits
        graph[i].append((j, -s*t, physical))
        graph[j].append((i, -s*t, physical))
    seen = {0: 1}; edges = []; todo = deque([0])
    while todo:
        i = todo.popleft()
        for j, ratio, physical in graph[i]:
            if j not in seen:
                seen[j] = seen[i] * ratio
                edges.append(physical)
                todo.append(j)
            assert seen[j] == seen[i] * ratio
    assert len(seen) == len(cells)
    return edges


def verify(n):
    side = n + 1
    w = side**2
    apex = w-1
    grid = [tuple(i*side+j for j in range(side)) for i in range(side)]
    rows = grid
    cols = list(zip(*grid))
    assert set().union(*map(set, rows)) == set().union(*map(set, cols)) == set(range(w))
    pivots = []; physical = []; next_label = w; source_tops = rows + cols
    chart_support = []
    for group in (rows, cols):
        support = {r for f in group for r,_ in boundary(f) if apex not in r}
        chart_support.append(support)
        for face in group:
            variables = [r for r,_ in boundary(face) if apex not in r]
            pivots.append(variables[0]); physical.append(face)
        # All three selected rows of the first prescribed face remain distinct
        # from the other group's physical supports, despite identical grounds.
        available = [r for r,_ in boundary(group[0]) if apex not in r]
        u,v = available[1:3]; pivots.extend([u,v])
        top_u=tuple(sorted((*u,apex))); top_v=tuple(sorted((*v,apex)))
        for word in ([(top_u,1)]*2+[(top_v,-1)], [(top_u,-1)]*3+[(top_v,1)]*2):
            cells,_,next_label=add_cycle(n,w,word,next_label)
            pivots.extend(avoiding_tree(cells,w,apex))
            physical.extend(cells)
    assert not chart_support[0] & chart_support[1]
    assert len(set(physical)) == len(physical) == len(set(pivots)) == len(pivots)
    assert all(apex not in r for r in pivots)
    table = inc(physical); indices = range(len(physical))
    square = [[dict(table[r]).get(j,0) for j in indices] for r in pivots]
    det = determinant(square)
    assert abs(det)==1
    # Every loan is already used by one old donor top, which shares a with
    # the original grid and at most one other point with either grown bag.
    ordinary_end = next_label
    donors = []
    for borrowed in range(w, ordinary_end):
        witnesses = tuple(range(next_label, next_label+n-1)); next_label += n-1
        f = tuple(sorted((apex,borrowed,*witnesses)))
        row = tuple(x for x in f if x != apex)
        assert row not in table and row not in pivots
        assert all(x >= ordinary_end for x in witnesses)
        donors.append(f)
    old = source_tops + donors
    assert set().union(*map(set,old))==set(range(next_label))
    assert all(apex in f for f in donors)
    # Each donor is a literal unit on a fresh cone row. Every remaining chart
    # row is then filled by the literal apex simplex on that row.
    return dict(dimension=n,ground=next_label,old_top=len(old),global_spare_vertices=0,
                grid_bag_overlap=w,grid_support_intersection=len(chart_support[0]&chart_support[1]),
                loans=ordinary_end-w,first_square=len(square),first_signed_determinant=det,
                donor_unit_columns=len(donors),final_top_faces=comb(next_label-1,n))


if __name__=='__main__':
    print(json.dumps([verify(n) for n in (2,3,4)],indent=2))
