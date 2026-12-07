"""Exact finite subchecks for the three exterior pencils of a ternary quadrangle."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
import json


def projective(n):
    return [v for v in product(range(3), repeat=n) if any(v) and next(x for x in v if x) == 1]


def canonical(v):
    if not any(v):
        return None
    f=next(x for x in v if x)
    return tuple(f*x % 3 for x in v)


def dot(u,v):
    return sum(a*b for a,b in zip(u,v)) % 3


K=projective(3)
quad={(1,0,0),(0,1,0),(0,0,1),(1,1,1)}
forms=[f for f in K if all(dot(f,p) for p in quad)]
assert len(forms)==3 and {x for x in K if all(dot(f,x) for f in forms)}==quad
assert {tuple(dot(f,x) for f in forms) for x in product(range(3),repeat=3)}==set(product(range(3),repeat=3))
balanced=0
for triple in combinations(product(range(3),repeat=3),3):
    if all(len({dot(f,x) for x in triple})==3 for f in forms):
        assert all(sum(x[j] for x in triple)%3==0 for j in range(3))
        balanced+=1

# Enumerate the 6-point multiset classification by meeting two unordered
# triples. The two masks encode coordinates with residues 1 and 2.
P=projective(4)
allmask=(1<<len(P))-1
signatures=[sum(1<<i for i,x in enumerate(P) if dot(f,x)==0) for f in P]
def addmask(state, pos):
    a,b=state
    zero=allmask^(a|b)
    return ((a&~pos)|(zero&pos), (b&~pos)|(a&pos))

index=defaultdict(list)
for triple in combinations_with_replacement(range(40),3):
    s=(0,0)
    for i in triple:s=addmask(s,signatures[i])
    index[s].append(triple)
six=set()
for (a,b), triples in index.items():
    for x in triples:
        for y in index.get((b,a),[]):
            row=tuple(sorted(x+y))
            assert all(c%3==0 for c in Counter(row).values())
            six.add(row)
assert len(six)==820

# Exhaust all 3-by-3 linear maps on the nine affine representatives above
# the complement of a fixed projective line.
affine=[(x,y,1) for x,y in product(range(3),repeat=2)]
byrank=Counter()
for vals in product(range(3),repeat=9):
    rows=[vals[:3],vals[3:6],vals[6:]]
    def image(x):return tuple(dot(r,x) for r in rows)
    if all(canonical(image(x)) in (quad|{None}) for x in affine):
        projective_image=set(canonical(image(x)) for x in K)-{None}
        assert len(projective_image)<=1
        byrank[int(bool(projective_image))]+=1
print(json.dumps({"exterior_forms":forms,
                  "balanced_affine_triples_all_collinear":balanced,
                  "projective_dual_points":len(P),"unordered_triples":11480,
                  "three_divisible_six_point_multisets":len(six),
                  "maps_checked":3**9,"nine_direction_map_test_survivors_by_rank":dict(sorted(byrank.items())),
                  "maximum_short_weight_on_a_projective_plane_from_argument":33},indent=2))
