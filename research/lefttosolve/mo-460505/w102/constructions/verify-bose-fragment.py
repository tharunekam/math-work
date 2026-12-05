"""Verify a complete auxiliary translation STS, its nonvector 27-plane, and failed balance.

Arithmetic uses ternary digit coordinates. Every direction not covered by the stored long
orbits is filled by its ordinary affine triples. The signed p-set difference identities
ensure this fills every pair once on all 2187 points.
"""
from collections import Counter
from itertools import combinations,product
import json
from pathlib import Path

root=Path(__file__).parent
data=json.loads((root/'bose-fragment.json').read_text())
ambient=list(product(range(3),repeat=7)); zero=ambient[0]

def plus(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def minus(a,b):return tuple((x-y)%3 for x,y in zip(a,b))
def negate(a):return tuple(-v%3 for v in a)
def project(a):return min(a,negate(a))

D={}
support=set()
for item in data['long_orbit_seeds']:
    T=[tuple(x) for x in item]; defect=plus(plus(*T[:2]),T[2])
    differences={minus(x,y) for x in T for y in T if x!=y}
    assert len(differences)==6 and not differences&D.keys()
    D.update({x:defect for x in differences})
    hosts={project(x) for x in differences}|{project(defect)}
    assert len(hosts)==4 and not hosts&support
    support.update(hosts)

def join(a,b):return plus(negate(plus(a,b)),D.get(minus(a,b),zero))

# Equivalently, at the origin, the block through each vector is well-defined,
# is distinct, and returns to that vector on the next join. Translation symmetry
# transfers these identities to every point.
for x in ambient[1:]:
    z=join(zero,x)
    assert z not in (zero,x) and join(zero,z)==x and join(x,z)==zero
assert len(D)==216
Q=sorted(tuple(i)+(t,) for i in data['sidon_rows'] for t in range(3)); qindex={x:i for i,x in enumerate(Q)}
qt=[[qindex[join(a,b)] for b in Q] for a in Q]

def hull(pts):
    q=list(pts); seen=set(q)
    for i,a in enumerate(q):
        for b in q[:i]:
            c=qt[a][b]
            if c not in seen:
                seen.add(c);q.append(c)
    return len(q)

hulls=Counter(hull(t) for t in combinations(range(27),3));assert hulls=={3:117,27:2808}
Q0=set(Q); shifts=Counter(len(Q0&{plus(x,u) for x in Q}) for u in ambient)
assert shifts=={0:1968,3:216,27:3}
# Find a closure equal to an ordinary nine-point affine plane.
for a,b in combinations(ambient[1:],2):
    if project(a)==project(b):continue
    directions={z for d in (a,b,plus(a,b),minus(a,b)) for z in (d,negate(d))}
    if not directions&D.keys():break
else:raise AssertionError('no ordinary vector plane')
print(json.dumps({'points':len(ambient),'blocks':len(ambient)*(len(ambient)-1)//6,
        'long_translation_orbits':len(data['long_orbit_seeds']), 'ordinary_directions':(len(ambient)-1-len(D))//2,
        'exhibited_plane_sizes_in_complete_auxiliary_design':[9,27], 'ordinary_plane_generators':[zero,a,b],
        'nonvector_plane_triangle_hulls':dict(hulls),'nonvector_plane_translation_intersections':dict(shifts),
        'nonvector_plane_orbit':729, 'all_pair_join_identities_at_zero':len(ambient)-1},indent=2))
