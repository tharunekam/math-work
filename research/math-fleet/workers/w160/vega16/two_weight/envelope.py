"""Compute the exact sparse-half envelope of all two-weight Vega16 graph blow-ups.

Core capacities are a and crown capacities b, with a,b nonnegative. Energies
below count each unordered edge once. All certificate checks use integers.
"""
from collections import Counter
from itertools import pairwise
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from model import EDGES, NEIGHBORS

RAYS = [(0,1),(1,4),(1,3),(1,2),(2,3),(3,4),(1,1),
        (4,3),(3,2),(2,1),(3,1),(4,1),(1,0)]
A = (1,4,0)
G = (0,3,1)
B = (3,-2,3)
C = (1,0,3)
LOW_PAIR = (2,8,0)
HIGH_PAIR = (2,2,4)


def edge_counts(mask):
    values = [0, 0, 0]
    for x,y in EDGES:
        if mask & (1 << x) and mask & (1 << y):
            values[int(x >= 8) + int(y >= 8)] += 1
    return values


def records():
    all_vertices = (1 << 16) - 1
    counts = [edge_counts(m) for m in range(1 << 16)]
    rows = Counter()
    for m, edges in enumerate(counts):
        u = 4 - (m & 255).bit_count()
        v = 4 - (m >> 8).bit_count()
        comp = counts[m ^ all_vertices]
        for j, neighbors in enumerate(NEIGHBORS):
            if m & (1 << j):
                continue
            nd = neighbors & m
            da, db = (nd & 255).bit_count(), (nd >> 8).bit_count()
            q = (edges[0]+u*da, edges[1]+u*db+v*da, edges[2]+v*db)
            ka = 2*da - (neighbors & 255).bit_count()
            kb = 2*db - (neighbors >> 8).bit_count()
            both = (edges[0]+comp[0]+u*ka, edges[1]+comp[1]+u*kb+v*ka,
                    edges[2]+comp[2]+v*kb)
            rows[(u,v,int(j<8),q,both)] += 1
    return rows


def polar(form, left, right):
    a,b = left
    c,d = right
    x,y,z = form
    return 2*x*a*c + y*(a*d+b*c) + 2*z*b*d


def dominates(form, target, left, right):
    difference = tuple(x-y for x,y in zip(form,target))
    return all(polar(difference,u,v) >= 0 for u,v in
               ((left,left), (left,right), (right,right)))


def evaluate(mask, pivot, pair=False):
    """Symbolic cost and feasibility of one proposed attaining half."""
    u, v = 4-(mask & 255).bit_count(), 4-(mask >> 8).bit_count()
    assert not (mask >> pivot) & 1
    inside = edge_counts(mask)
    nd = NEIGHBORS[pivot]
    x, y = (nd & mask & 255).bit_count(), ((nd & mask) >> 8).bit_count()
    if pair:
        inside = [s+t for s,t in zip(inside,edge_counts(mask^65535))]
        x, y = 2*x-(nd & 255).bit_count(), 2*y-(nd >> 8).bit_count()
    return ((inside[0]+u*x,inside[1]+u*y+v*x,inside[2]+v*y), u, v, int(pivot<8))


def feasible(u,v,p,ray):
    a,b = ray
    t = u*a + v*b
    return 0 <= t <= p*a + (1-p)*b


def upper():
    for witness, form, interval in [
        ((5391,15),A,((0,1),(1,0))),
        ((25631,5),G,((1,2),(2,3))),
        ((18936,15),B,((2,3),(1,1))),
        ((18808,15),C,((1,1),(1,0)))]:
        cost,u,v,p = evaluate(*witness)
        assert cost == form and all(feasible(u,v,p,r) for r in interval)
    for m,form in [(27151,A), (27000,(1,1,2))]:
        assert (m&255).bit_count() == (m>>8).bit_count() == 4
        assert tuple(edge_counts(m)) == tuple(edge_counts(65535^m)) == form


def audit():
    upper()
    rows = records()
    # Each feasible interval is bounded by a ray where t=0 or t=cap.
    for u,v,p,_,_ in rows:
        for x,y in ((u,v),(p-u,1-p-v)):
            if x*y < 0:
                assert any(x*a + y*b == 0 for a,b in RAYS)
    sectors = [(r,r) for r in RAYS] + list(pairwise(RAYS))
    checks, physical = 0, 0
    for (u,v,p,q,both), multiplicity in rows.items():
        for lo,hi in sectors:
            if not (feasible(u,v,p,lo) and feasible(u,v,p,hi)):
                continue
            a,b = hi
            if 2*a <= b:
                choices = (A,)
            elif 3*a <= 2*b:
                choices = (A,G)
            elif a <= b:
                choices = (B,)
            else:
                choices = (C,)
            assert any(dominates(q,f,lo,hi) for f in choices), (u,v,p,q,lo,hi)
            pair_bound = LOW_PAIR if 3*a <= 2*b else HIGH_PAIR
            assert dominates(both,pair_bound,lo,hi), (u,v,p,both,lo,hi)
            checks += 1
            physical += multiplicity
    result = {"graph_vertices":16, "graph_edges":len(EDGES),
              "mask_pivots":sum(rows.values()), "distinct_coefficient_records":len(rows),
              "boundary_rays":len(RAYS), "verified_record_sector_pairs":checks,
              "verified_mask_pivot_sector_pairs":physical, "arithmetic":"integers"}
    assert result["mask_pivots"] == 524288 and checks == 103832 and physical == 3725536
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    audit()
