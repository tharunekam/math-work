from fractions import Fraction as F
from itertools import product
import json
pairs={(x,y):[] for x in range(5) for y in range(5)}
for vertex in product((F(1,3),F(2,3)), repeat=5):
    def lam(i,b): return (1-vertex[(i+1)%5]) if b else vertex[i]
    def coeff(i,b,j):
        if j in (i,(i+2)%5): return F(1)
        if j==(i+(4 if b else 3))%5: return lam(i,b)
        return F(0)
    for x,y in pairs:
        pairs[(x,y)].append(sum((coeff(i,b,x)*coeff(i,b,y) for i in range(5) for b in (False,True)), F(0))/10)
rows=[]
for (x,y),vals in pairs.items():
    legal=((x+1)%5==y or (y+1)%5==x)
    lo,hi=min(vals),max(vals)
    assert (lo>=F(1,15)) if legal else (hi<=F(7,15))
    if not legal and x!=y: assert hi<=F(1,3)
    rows.append(dict(x=x,y=y,legal=legal,minimum_over_cube_vertices=str(lo),maximum_over_cube_vertices=str(hi)))
assert F(7,5)+4*F(1,40)==F(3,2)
assert F(1,5)-F(1,40)==F(7,40)
assert F(1,40)/F(7,40)==F(1,7)
assert -F(1,15)+F(7,15)/7==0
print(json.dumps(dict(status="independent_exact_rational_audit_pass",coefficient_cube_vertices=32,ordered_pairs=25,diagonal_max="41/90",claimed_illegal_cap="7/15",legal_min="1/15",other_illegal_max="1/3",vertex_bound_argument="diagonal functions convex; off-diagonal functions affine; extremes occur at endpoints",rows=rows),indent=2))
