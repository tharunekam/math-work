"""Verify the pentagon interpolation regions for the registered Vega16 graph."""
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GRAPH = json.loads((ROOT.parent / "graph-audit.json").read_text())
EDGES = GRAPH["edges"]
N = 16
ALL = (1 << N) - 1

def mass(w, mask):
    return sum(x for i, x in enumerate(w) if mask >> i & 1)

def induced_cycle(mask):
    if mask.bit_count() != 5:
        return False
    inside = [(i,j) for i,j in EDGES if (mask >> i & 1) and (mask >> j & 1)]
    return all(sum(i == v or j == v for i,j in inside) == 2
               for v in range(N) if mask >> v & 1)

def neighbors(f):
    out = [0]*N
    for i,j in EDGES:
        out[i] += f[j]
        out[j] += f[i]
    return tuple(out)

@cache
def endpoint(cycle, saturated, pivot):
    if cycle == 0:
        assert 0 <= saturated <= ALL and saturated.bit_count() == 8 and pivot == -1
        w = (5,)*N
        s = tuple(5*(saturated >> i & 1) for i in range(N))
        bound = 400
    else:
        assert induced_cycle(cycle)
        assert saturated >= 0 and saturated & cycle == saturated and saturated.bit_count() == 2
        assert 0 <= pivot < N and (cycle >> pivot & 1) and not (saturated >> pivot & 1)
        w = tuple(16*(cycle >> i & 1) for i in range(N))
        s = tuple(8 if i == pivot else 16*(saturated >> i & 1) for i in range(N))
        bound = 512
    r = tuple(x-y for x,y in zip(w,s))
    assert sum(w) == 80 and sum(s) == sum(r) == 40 and min(s+r) >= 0
    return w,s,r,neighbors(s),neighbors(r),bound

def paired_cross(p,q):
    return sum(x*y + a*b for x,y,a,b in zip(p[3],q[1],p[4],q[2]))

def basis_positions(vectors):
    rows = []
    pivots = []
    keep = []
    for i, vector in enumerate(vectors):
        row = list(map(Fraction, vector))
        for pivot, basis in zip(pivots,rows):
            if row[pivot]:
                coef = row[pivot]
                row = [x-coef*y for x,y in zip(row,basis)]
        pivot = next((j for j,x in enumerate(row) if x), None)
        if pivot is not None:
            rows.append([x/row[pivot] for x in row])
            pivots.append(pivot)
            keep.append(i)
    return keep

def verify():
    data = json.loads((ROOT/"regions.json").read_text())
    assert data["scale"] == 80
    cycles = {c for c in range(1 << N) if induced_cycle(c)}
    assert len(cycles) == 158
    total = 0
    covered, rays = set(), set()
    full = []
    largest = largest_full = 0
    example = data["interior_example"]
    example_basis = None
    for k,(uniform,lines) in enumerate(data["polytopes"]):
        names = {c for c,_,_ in lines}
        assert len(names) == len(lines)
        pts = [endpoint(*row) for row in lines]
        covered.update(names)
        if uniform != -1:
            rays.update(names)
            pts.insert(0, endpoint(0,uniform,-1))
        for p,q in combinations_with_replacement(pts,2):
            assert 2*paired_cross(p,q) <= p[5]+q[5], (k,p,q)
            total += 1
        assert all(paired_cross(p,p) == p[5] for p in pts)
        basis = basis_positions([p[0] for p in pts])
        largest = max(largest,len(lines))
        if len(basis) == 16:
            full.append(k)
            largest_full = max(largest_full,len(lines))
        if k == example["polytope"]:
            assert len(basis) == 16 and uniform != -1
            extra = example["preferred_cycle"]
            assert extra in names
            w = [sum(p[0][i] for p in pts) + example["extra_copies"]*16*(extra >> i & 1)
                 for i in range(N)]
            t = sum(w)
            assert (w,t) == (example["weights"],example["total"])
            assert 2*mass(w,255)>t and mass(w,0x9500)<mass(w,0x6a00)
            assert (mass(w,255),mass(w,0x9500),mass(w,0x6a00)) == (
                example["core"],example["oriented_left"],example["oriented_right"])
            assert min(w)>0
            indep = max(mass(w,m) for m in range(1 << N)
                        if not any(m >> i & 1 and m >> j & 1 for i,j in EDGES))
            energy = 2*sum(w[i]*w[j] for i,j in EDGES)
            assert (indep,energy)==(example["maximum_independent"],example["ordered_energy"])
            assert 5*indep<2*t and 25*energy>4*t*t
            example_basis = basis
    oriented = {c for c in cycles if (c & 255).bit_count() >= 3 and
                (c & 0x9500).bit_count() <= (c & 0x6a00).bit_count()}
    assert cycles == covered and oriented <= rays and example_basis is not None
    return dict(polytopes=len(data["polytopes"]),full_dimension=len(full),
                distinct_cycles=len(covered),cycles_connected_to_uniform=len(rays),
                pairs_checked=total,largest_cycle_set=largest,largest_full_dimension_cycle_set=largest_full,
                heavy_oriented_cycles=len(oriented),full_dimension_examples=full,
                independent_endpoint_positions=example_basis)

if __name__ == "__main__":
    result = verify()
    assert result == json.loads((ROOT/"receipt.json").read_text())
    print(json.dumps(result, indent=2))
