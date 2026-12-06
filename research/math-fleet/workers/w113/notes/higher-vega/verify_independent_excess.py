"""Check all maximal independent faces, their cross degrees and the continuous bound."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path

here = Path(__file__).resolve().parent
packed = (here / "independent-excess.json").read_bytes()
data = json.loads(packed)
graph = (here / "six-cuts-and-folds.json").read_bytes()
assert sha256(graph).hexdigest() == data["graph_sha256"]
A = json.loads(graph)["rows"]
V = list(range(16))
assert all((A[i] >> j & 1) == (A[j] >> i & 1) for i in V for j in V)
def vertices(mask):
    return [i for i in V if mask >> i & 1]
def edges(mask):
    return sum((A[i] & mask).bit_count() for i in vertices(mask)) // 2
independent = {m for m in range(1, 2**16) if edges(m) == 0}
maximal = {m for m in independent if all(m | (1<<i) not in independent for i in V if not m >> i & 1)}
assert len(maximal) == 30 and len(independent) == 442
assert {int(m) for m in data["policies"]} == maximal
assert all(any(not(m & ~s) for s in maximal) for m in independent)
bounds = {}
mixed = 0
for mask in sorted(maximal):
    policy = data["policies"][str(mask)]
    assert all(isinstance(n,int) and n > 0 and p.bit_count() == 8 for p,n in policy)
    W = sum(n for _,n in policy)
    e = Fraction(sum(n * edges(p) for p,n in policy), W)
    degrees = [Fraction(sum(n * (p & A[i]).bit_count() for p,n in policy), W) for i in vertices(mask)]
    mixed += len(degrees)*len(policy)
    c, s = max(degrees)/32, e/256
    vals = [(Fraction(0),Fraction(0)),(Fraction(1),s)]
    if c > s:
        t = c/(2*(c-s))
        if 0 < t < 1:
            vals.append((t, s*t*t + c*t*(1-t)))
    t, value = max(vals,key=lambda pair: pair[1])
    bounds[mask] = (value,t)
worst = max(v for v,_ in bounds.values())
assert worst == Fraction(7,361) < Fraction(1,50)
worst_masks = {m: str(t) for m,(v,t) in bounds.items() if v == worst}
assert worst_masks == {27136: "16/19", 38144: "16/19"}
print(json.dumps({"packet_sha256":sha256(packed).hexdigest(),"nonempty_independent_masks":len(independent),
                  "maximal_masks":len(maximal),"original_cut_degrees":mixed,
                  "face_upper_bounds":dict(sorted(Counter(str(v) for v,_ in bounds.values()).items())),
                  "worst":str(worst),"uniform_coefficient_at_worst":worst_masks,
                  "l1_tube_radius_to_one_fiftieth":str(4*(Fraction(1,50)-worst))},indent=2))
