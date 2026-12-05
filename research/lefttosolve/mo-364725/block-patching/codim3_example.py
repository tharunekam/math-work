"""Verify an acyclic nine-vertex pair of local 3-trees and its 13-vertex completion."""
from collections import Counter
from itertools import combinations
import hashlib
import json

def boundary(cell):
    return {cell[:i] + cell[i+1:]: (-1)**i for i in range(len(cell))}

def bareiss(matrix):
    data = [row[:] for row in matrix]
    sign, previous = 1, 1
    for i in range(len(data) - 1):
        pivot_row = next((j for j in range(i,len(data)) if data[j][i]), None)
        if pivot_row is None:
            return 0
        if pivot_row != i:
            data[i], data[pivot_row] = data[pivot_row], data[i]
            sign = -sign
        pivot = data[i][i]
        for j in range(i+1,len(data)):
            for k in range(i+1,len(data)):
                num = data[j][k]*pivot - data[j][i]*data[i][k]
                q, rem = divmod(num, previous)
                assert rem == 0
                data[j][k] = q
        previous = pivot
    return sign * (data[-1][-1] if data else 1)

def local_tree(block, path):
    avoided = {tuple(sorted(e)) for e in zip(path, path[1:])}
    facets = {t for t in combinations(block,4) if tuple(v for v in block if v not in t) not in avoided}
    assert len(facets) == 10
    assert all(any(set(r) < set(t) for t in facets) for r in combinations(block,3))
    seen = {next(iter(facets))}
    while True:
        nxt = seen | {t for t in facets if any(len(set(t)&set(s)) == 3 for s in seen)}
        if seen == nxt:
            break
        seen = nxt
    assert seen == facets and set().union(*map(set,seen)) == set(block)
    assert not set.intersection(*map(set,facets))
    return facets

def chart_det(facets, vertices, apex):
    rows = list(combinations((v for v in vertices if v != apex),3))
    cols = sorted(facets)
    assert len(rows) == len(cols)
    incidence = {t: boundary(t) for t in cols}
    cone = [t for t in cols if apex in t]
    pivots = {tuple(v for v in t if v != apex) for t in cone}
    assert len(pivots) == len(cone)
    for t in cone:
        entries = [(r,c) for r,c in incidence[t].items() if apex not in r]
        assert len(entries) == 1 and abs(entries[0][1]) == 1
    residual_rows = [r for r in rows if r not in pivots]
    residual_cols = [t for t in cols if apex not in t]
    determinant = bareiss([[incidence[t].get(r,0) for t in residual_cols] for r in residual_rows])
    return {'order':len(rows),'unit_pivots':len(cone),'residual_order':len(residual_cols),
            'absolute_determinant':abs(determinant)}

def all_faces(facets):
    return {s for t in facets for n in range(1,len(t)+1) for s in combinations(t,n)}

vertices = tuple(range(13))
apex = 0
left = (0,1,2,3,4,5)
right = (0,1,2,6,7,8)
local = [local_tree(left,(0,3,1,4,2,5)), local_tree(right,(0,6,1,7,2,8))]
local_cert = [chart_det(f,b,apex) for f,b in zip(local,[left,right])]
old_top = local[0] | local[1]
old = all_faces(old_top | {(8,9),(9,10),(10,11),(11,12)})
assert {t for t in old if len(t) == 4} == old_top
all_top = old_top | {tuple(sorted((apex,*r))) for r in combinations(vertices[1:],3)
                     if not (set(r) <= set(left) or set(r) <= set(right))}
new = all_faces(all_top)
assert old <= new and set(combinations(vertices,3)) <= new
cert = chart_det(all_top,vertices,apex)
assert all(c['absolute_determinant'] == 1 for c in [*local_cert,cert])
assert cert['order'] == 220 and len(old_top) == 20
record = dict(old_face_vector=dict(sorted(Counter(map(len,old)).items())),
              new_face_vector=dict(sorted(Counter(map(len,new)).items())),
              local_determinant_certificates=local_cert, global_determinant_certificate=cert,
              old_top_count=len(old_top), added_top_count=len(all_top-old_top),
              global_top_sha256=hashlib.sha256(json.dumps(sorted(all_top),separators=(',',':')).encode()).hexdigest())
print(json.dumps(record,indent=2,sort_keys=True))
