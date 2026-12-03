"""Finite checks of the cap hypotheses, plus a signed quotient example with a private diagonal."""
from functools import cache
from itertools import combinations
from math import comb
import json
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

@cache
def triangulations(v):
    if len(v)<=2:
        return (frozenset(),)
    return tuple(x|y|{(v[0],v[k],v[-1])}
                 for k in range(1,len(v)-1)
                 for x in triangulations(v[:k+1]) for y in triangulations(v[k:]))

def boundary(rows,cols):
    return Matrix([[next(((-1)**i for i in range(3) if t[:i]+t[i+1:]==e),0) for t in cols] for e in rows])

counts={}
for n in range(3,9):
    v=tuple(range(n))
    checked=triangulations(v)
    assert len(checked)==len(set(checked))==comb(2*(n-2),n-2)//(n-1)
    for cap in checked:
        assert len(cap)==n-2
        for s in range(2,n+1):
            for vertices in combinations(v,s):
                assert sum(set(t)<=set(vertices) for t in cap)<=s-2
    counts[n]=len(checked)

n=7
P=sorted(tuple(sorted((i,(i+1)%n,n))) for i in range(n))
cap=sorted(triangulations(tuple(range(n)))[-1])
C={tuple(sorted((i,(i+1)%n))) for i in range(n)}
old_edges=set().union(*(set(combinations(t,2)) for t in P))
cap_edges=set().union(*(set(combinations(t,2)) for t in cap))
assert cap_edges&old_edges==C
private=sorted(cap_edges-C)
assert len(private)==n-3
P_rel=boundary(sorted(old_edges-C),P)
aug=boundary(sorted(old_edges|cap_edges),P+cap)
disk=boundary(sorted(cap_edges),cap)
def factors(mat):
    return [abs(int(x)) for x in smith_normal_form(mat,domain=ZZ).diagonal() if x]
assert factors(P_rel)==[1]*(n-1)
assert factors(disk)==[1]*(n-2)
assert factors(aug)==[1]*(2*n-3)
assert factors(boundary(private,cap))==[1]*(n-3)
print(json.dumps({'convex_polygon_triangulations_by_vertex_count':counts,'hereditary_triangle_count_checked_on_every_subset':True,
 'local_integral_quotient_example':{'old_nonapex_vertices':8,'polygon_length':7,'example':'P is the cone over the heptagon boundary, D is a heptagon triangulation. Use only polygon edges for the overlap.',
 'private_diagonal_count':len(private),'augmented_image_integer_smith_units':len(factors(aug)),'designated_image_integer_smith_units':len(factors(disk)),
 'projected_image_integer_smith_units':len(factors(P_rel)),'rank_private_diagonal_operator':len(factors(boundary(private,cap)))},
 'scope':'Checks support and coordinate algebra. These do not assert that the illustrative arrangement is an actual branch/link configuration of a specified acyclic 3-complex.'},indent=2))
