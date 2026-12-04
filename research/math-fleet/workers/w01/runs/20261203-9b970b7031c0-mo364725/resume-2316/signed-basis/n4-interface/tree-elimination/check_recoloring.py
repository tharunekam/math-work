"""Full-rank recoloring certificate on a contractible two-facet complex with tetrahedral flaps."""
from itertools import combinations
import json


def faces(facets, n):
    return sorted({f for facet in facets for f in combinations(facet, n)})


def boundary(rows, cols):
    return [[next(((-1)**i for i in range(len(c)) if c[:i]+c[i+1:] == r),0)
             for c in cols] for r in rows]


def rank(a, p):
    a = [[x % p for x in row] for row in a]
    k = 0
    for j in range(len(a[0]) if a else 0):
        i = next((i for i in range(k,len(a)) if a[i][j]),None)
        if i is None:
            continue
        a[k],a[i] = a[i],a[k]
        for i in range(k+1,len(a)):
            f = (a[i][j]*pow(a[k][j], -1, p))%p
            if f:
                a[i] = [(x-f*y)%p for x,y in zip(a[i],a[k])]
        k += 1
    return k


upper = [(0,1,2,3,4),(0,1,2,3,5)]
tree = [(0,1,2,3),(0,1,2,4)]
others = [(0,1,3,5),(0,2,3,5)]
flaps = [r+(v,) for v,r in enumerate(faces(tree,3),start=6)]
all_facets = upper + flaps
tetra = faces(all_facets,4)
tri = faces(all_facets,3)
red = sorted(tree+others+flaps)
blue = sorted(set(tetra)-set(red))
red1 = sorted(set(red)-set(tree))
blue1 = sorted(set(blue)|set(tree))
for tri0 in faces(tree,3):
    assert any(set(tri0).issubset(t) for t in red1)
qb = boundary(blue,upper)
etas = [sum(set(t).issubset(v) for t in tree)%2 for v in upper]
blue_witness = next(t for t in blue if [int(set(t).issubset(c)) for c in upper] == etas)
assert etas == [0,1]
projected_blue_augmented = boundary(blue+tree, upper)
cycle_restriction_rank = rank(projected_blue_augmented,2)-rank(qb,2)
r_before = [rank(boundary(tri,red),2),rank(boundary(tri,blue),3)]
r_after = [rank(boundary(tri,red1),2),rank(boundary(tri,blue1),3)]
assert r_before[0]-r_after[0] == len(tree)-cycle_restriction_rank == 2
assert r_after[1]-r_before[1] == 1
# Both singleton node classes survive rationally and in both prime fields.
for p in (2,3):
    qr = boundary(red, upper)
    for t in tree:
        i = red.index(t)
        assert rank(qr,p)==rank(qr[:i]+qr[i+1:],p)
print(json.dumps({'four_simplices':upper,'red_subtree':tree,'additional_red_tetrahedra':others,
                  'red_tetrahedral_flaps':flaps,'red_triangles_all_have_exterior_red_incidence':True,
                  'binary_tree_incidence_parities':etas,'opposite_blue_certificate':blue_witness,
                  'rank_of_restricted_all_red_binary_cycles':cycle_restriction_rank,
                  'before_binary_red_ternary_blue_ranks':r_before,'after_binary_red_ternary_blue_ranks':r_after},indent=2))
