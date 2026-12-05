"""Replay the two four-defect projections and exhibit a positive-crown family.

The copied order uses 0..7 for the core, 8..15 for the crown. All edge and
mass computations are exact. This audit checks the sufficient hypotheses of
the projected-selector theorem, independently of Lean's table evaluation.
"""
from fractions import Fraction
from itertools import product
import json
from model import adjacent, EDGES


def projections():
    for a,b,h,k in product((2,3),(2,3),range(8),range(8)):
        yield list(range(8))+[5,0,a,5,0,b,h,k]


def bads(phi):
    return tuple((i,j) for i,j in EDGES if not adjacent(phi[i],phi[j]))


def projected_score(w, phi):
    W = [sum(w[k] for k,c in enumerate(phi) if c==i) for i in range(8)]
    u = min(2-5*sum(W[(i+j)%8] for j in range(3)) for i in range(8))
    loss = 2*sum(w[i]*w[j] for i,j in bads(phi))
    return u,loss,(u+6*u*u)/25


def run():
    maps = list(projections())
    defects = [(len(bads(phi)),phi) for phi in maps]
    least = min(n for n,phi in defects)
    assert least == 4
    short = [phi for n,phi in defects if n == least]
    first, second = sorted(short, key=lambda phi: phi[10])
    assert bads(first) == ((8,13),(8,14),(9,10),(9,15))
    assert bads(second) == ((10,11),(11,15),(12,13),(12,14))
    # Keep each class total exactly 1/8 while allowing all eight crown
    # capacities to be positive. Crown masses sum to 0.0806.
    c = [1,450,1,1,350,1,1,1]
    w = [1250-sum(v for k,v in enumerate(c) if first[8+k]==i) for i in range(8)]+c
    w = [Fraction(v,10000) for v in w]
    assert all(v>0 for v in w) and sum(w)==1 and sum(w[:8])>Fraction(1,2)
    assert w[8]+w[10]+w[12]+w[15]<=w[9]+w[11]+w[13]+w[14]
    u,loss,allowed = projected_score(w,first)
    assert u==Fraction(1,8) and loss<allowed
    return {'core_preserving_maps_exhausted':len(maps),'best_edge_defect_count':least,
            'minimizers':[{'crown_images':p[8:],'defective_unordered_edges':bads(p)} for p in (first,second)],
            'strictly_positive_example':{'weights':list(map(str,w)),'core_mass':str(sum(w[:8])),
                 'crown_mass':str(sum(w[8:])),'barycentric_floor':str(u),'ordered_defect':str(loss),
                 'available_margin':str(allowed)}}


if __name__=='__main__':print(json.dumps(run(),indent=2))
