"""Independent integer replay of the complete 1/20 coordinate-floor simplex."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path

base = Path(__file__).parent
packet = (base / "floor20-mixed-selectors.json").read_bytes()
data = json.loads(packet)
graph = (base / "six-cuts-and-folds.json").read_bytes()
assert sha256(graph).hexdigest() == data["graph_sha256"]
adj = json.loads(graph)["rows"]
vertices = list(range(len(adj)))
edges = [(i,j) for i in vertices for j in range(i) if adj[i] >> j & 1]
assert len(vertices) == 16 and len(edges) == 41
D, b = data["D"], data["base"]
assert (D,b) == (20,1)
group, rows = data["group"], data["selectors"]
assert len(group) == len({tuple(p) for p in group}) == 4
assert len(rows) == 13
for perm in group:
    assert sorted(perm) == vertices
    assert all(adj[perm[i]] >> perm[j] & 1 for i,j in edges)
corners = list(combinations_with_replacement(vertices,2))
coeff = []
for family in rows:
    m = dict.fromkeys(corners,0)
    for perm in group:
        physical = [None]*16
        for i,half in enumerate(family):
            assert len(half)==16
            mapped=[None]*16
            for j in vertices:
                mapped[perm[j]]=half[j]
            k=perm[i]
            assert all(type(v) is int and 0 <= v <= (10 if j == k else 2) for j,v in enumerate(mapped))
            assert sum(mapped)==D
            physical[k]=mapped
        assert all(v is not None for v in physical)
        for i,j in corners:
            h,k=physical[i],physical[j]
            m[i,j]+=sum(h[a]*k[c]+h[c]*k[a] for a,c in edges)
    coeff.append(m)

def bound(weights):
    assert len(weights)==len(rows) and all(type(n) is int and n>0 for n in weights)
    vals={p:sum(n*c[p] for n,c in zip(weights,coeff)) for p in corners}
    value=Fraction(max(vals.values()),8*D*D*len(group)*sum(weights))
    assert value < Fraction(1,50)
    return {"weight_sum":sum(weights),"upper":str(value),"under_one_fiftieth":str(Fraction(1,50)-value),
            "worst_corner_pairs":[pair for pair,v in vals.items() if v==max(vals.values())]}

quantitative=bound(data["weights"])
compact=bound(data["small_weights"])
assert quantitative["upper"] == str(Fraction(2556904,128000000))
assert compact["upper"] == str(Fraction(49632,2483200))
print(json.dumps({"packet":sha256(packet).hexdigest(),"floor":"1/20","physical_halves":len(rows)*len(group)*16,
                  "mixed_checks":len(rows)*len(group)*len(corners),"quantitative":quantitative,"compact":compact},indent=2))
