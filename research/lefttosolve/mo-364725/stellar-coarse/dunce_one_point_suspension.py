"""An actual 26-by-26 physical unit in a closed binary-independent family."""
from collections import Counter
from itertools import combinations
import json

def facets(simplex):
    return [simplex[:i]+simplex[i+1:] for i in range(len(simplex))]

def determinant(rows, columns):
    """Fraction-free integer elimination of the oriented incidence minor."""
    matrix = [[0 for c in columns] for r in rows]
    where = {r:i for i,r in enumerate(rows)}
    for j,c in enumerate(columns):
        for k,r in enumerate(facets(c)):
            if r in where:
                matrix[where[r]][j] = (-1)**k
    sign = previous = 1
    for k in range(len(matrix)-1):
        pivot = next((i for i in range(k,len(matrix)) if matrix[i][k]),None)
        if pivot is None: return 0
        if pivot!=k:
            matrix[pivot],matrix[k] = matrix[k],matrix[pivot]
            sign = -sign
        for i in range(k+1,len(matrix)):
            for j in range(k+1,len(matrix)):
                numerator = matrix[k][k]*matrix[i][j]-matrix[i][k]*matrix[k][j]
                assert numerator%previous == 0
                matrix[i][j]=numerator//previous
        previous=matrix[k][k]
    return sign*matrix[-1][-1]

triangles=[tuple(map(int,s)) for s in
    "124 125 145 234 348 458 568 256 236 138 128 278 678 237 137 167 136".split()]
assert all(t==tuple(sorted(t)) for t in triangles)
edges=sorted({e for t in triangles for e in facets(t)})
vertices=sorted({x for t in triangles for x in t})
components={v:v for v in vertices}
def root(v):
    while components[v]!=v: v=components[v]
    return v
cotree=[]
for e in edges:
    a,b=map(root,e)
    if a==b: cotree.append(e)
    else: components[a]=b
assert len({root(v) for v in vertices})==1
assert len(cotree)==len(triangles)
ordinary_det=determinant(cotree,triangles)
assert abs(ordinary_det)==1
v,x,y=1,0,9
tops=[]
rows=[]
for t in triangles:
    if v in t:
        tops.append(tuple(sorted((x,y,*(w for w in t if w!=v)))))
    else:
        tops.extend([tuple(sorted((x,*t))),tuple(sorted((y,*t)))])
        rows.append(t)
for e in cotree:
    rows.append(tuple(sorted((x,y,*(w for w in e if w!=v)))) if v in e
                else tuple(sorted((x,*e))))
tops=sorted(tops)
rows=sorted(rows)
degrees=Counter(f for t in tops for f in facets(t))
actual=determinant(rows,tops)
assert len(rows)==len(set(rows))==len(tops)==len(set(tops))==26
assert min(degrees.values())>=2 and abs(actual)==1
print(json.dumps({"tetrahedra":tops,"selected_actual_triangles":rows,
  "triangle_valences":dict(Counter(degrees.values())),"ordinary_determinant":ordinary_det,
  "one_point_suspension_determinant":actual},sort_keys=True))
