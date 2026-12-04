"""List Gram forms sufficient for the minimum rare count on a square grid.

Q(x,y)=A*x*x+B*x*y+C*y*y with A>0 and B*B<4*A*C. Collisions
Q(u)=Q(v) in projective Gram space are projective lines. Distinct
collision lines meet, if at all in the positive cone, at the integer
Gram vector given by the cross product of their primitive normals.
A generic point of a single collision line needs only one positive
intersection whose partition coarsens its own. This script asserts
that such an intersection exists for every feasible line on this grid.
"""
from itertools import combinations
from math import gcd
import sys

def primitive(v):
    d = gcd(*v)
    v = tuple(a // d for a in v)
    return v if next(a for a in v if a) > 0 else tuple(-a for a in v)

def cross(u, v):
    a, b, c = u
    x, y, z = v
    return (b*z-c*y, c*x-a*z, a*y-b*x)

def arrangements(side):
    directions = {(x*x, x*y, y*y)
                  for x in range(1-side, side)
                  for y in range(1-side, side) if x or y}
    normals = {primitive(tuple(a-b for a,b in zip(u,v)))
               for u,v in combinations(directions, 2)}
    # A definite or semidefinite normal cannot vanish at a positive Gram form.
    normals = {v for v in normals if v[0]*v[2] < v[1]**2}
    covered = set()
    forms = set()
    for u, v in combinations(normals, 2):
        a,b,c = primitive(cross(u,v))
        if a > 0 and b*b < 4*a*c:
            covered.update([u,v])
            # Exchanging axes and reflecting the x coordinate preserve this board.
            forms.add((min(a,c), abs(b), max(a,c)))
    assert covered == normals
    assert forms
    return len(directions), len(normals), sorted(forms)

if __name__ == '__main__':
    side = int(sys.argv[1])
    directions, lines, forms = arrangements(side)
    print(f"side={side} unsigned_directions={directions} realizable_lines={lines}"
          f" intersection_forms_mod_symmetry={len(forms)}", file=sys.stderr)
    for form in forms:
        print(*form)
