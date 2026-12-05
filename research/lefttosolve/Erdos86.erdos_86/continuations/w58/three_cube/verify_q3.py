"""Exhaust the 12 edges of Q3 using unordered endpoint pairs, direct flag dot products and fractions."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import hashlib
import json

here = Path(__file__).resolve().parent
packet = (here / "q3_certificate.json").read_bytes()
spec = json.loads(packet)
D = spec["denominator"]
tests = spec["tests"]
assert D > 0 and all(t in (0, 1) and w >= 0 and len(f) == 8 for t, w, f in tests)
def edge(x, y):
    return tuple(sorted((x, y)))
edges = sorted({edge(x, x^(1<<i)) for x in range(8) for i in range(3)})
faces = {
    frozenset((edge(x,x^a),edge(x,x^b),edge(x^a,x^a^b),edge(x^b,x^a^b)))
    for x in range(8) for a,b in combinations((1,2,4),2)
}
assert len(edges) == 12 and len(faces) == 6

def gram(t, a, b):
    return sum(weight*vec[a]*vec[b] for typ, weight, vec in tests if typ == t)
assert all(gram(t,a,b) == gram(t,b,a) for t in (0,1) for a in range(8) for b in range(8))
def reverse(a):
    return (a & 4) + (a & 1)*2 + (a & 2)//2
assert all(gram(t,a,b) == gram(t,reverse(a),reverse(b))
           for t in (0,1) for a in range(8) for b in range(8))
bound = Fraction(31,50)
cap = max(gram(t,s,s) for t in (0,1) for s in range(8))
maximum = None
maximizers = []
square_free = 0
for mask in range(1 << len(edges)):
    h = {e for i,e in enumerate(edges) if (mask>>i)&1}
    if any(face <= h for face in faces):
        continue
    square_free += 1
    total = len(h)*D
    for x,y in edges:
        ci = x^y
        flags = []
        for trans in (1,2,4):
            if trans != ci:
                flags.append(4*(edge(x^trans,y^trans) in h)
                             +2*(edge(x,x^trans) in h)+(edge(y,y^trans) in h))
        total += gram(int((x,y) in h),*flags)
    value = Fraction(total,12*D)
    assert value <= bound
    if maximum is None or value > maximum:
        maximum, maximizers = value, [mask]
    elif value == maximum:
        maximizers.append(mask)
assert square_free == 2902 and maximum == bound and cap == 11886
receipt = {"all_labelled_masks":4096,"square_free_masks":square_free,
           "max_score":str(maximum),"maximizer_count":len(maximizers),
           "one_maximizer":maximizers[0],"max_gram_diagonal":cap,"denominator":D,
           "cost_per_n_minus_two":str(Fraction(cap,D)),
           "certificate_sha256":hashlib.sha256(packet).hexdigest()}
print(json.dumps(receipt,sort_keys=True))
