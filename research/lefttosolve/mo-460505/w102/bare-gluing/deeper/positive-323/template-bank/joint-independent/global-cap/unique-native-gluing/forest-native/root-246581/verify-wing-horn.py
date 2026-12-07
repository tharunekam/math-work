"""Replay all four short-axis implications for each of 4,709 signed roots.

Usage: python3 verify-wing-horn.py wing-horn-4709.json absolute-signed-638235.json
Place verify-local-cycle.py beside this script.
"""

import base64
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
from struct import Struct
import sys
import zlib

geometry_path = Path(__file__).with_name("verify-local-cycle.py")
spec = importlib.util.spec_from_file_location("local_cycle", geometry_path)
geom = importlib.util.module_from_spec(spec)
spec.loader.exec_module(geom)

def load(path):
    return json.loads(Path(path).read_bytes())

corpus, absolute = map(load, sys.argv[1:])
bits = zlib.decompress(base64.b64decode(absolute["bitmask_zlib_base64"]))
assert sha256(bits).hexdigest() == "3f5aa35610193a3e6105955bfa90ce3986a68437234c9e44ec8ed13c6a6c3584"
raw = base64.b64decode(corpus["raw_records_base64"])
assert sha256(raw).hexdigest() == corpus["raw_sha256"]
original = geom.original_signed_map()
projective, add, neg = geom.projective, geom.add, geom.neg
N = geom.N

def absent(d, t):
    key = N * d + t
    return bool(bits[key // 8] & (1 << (key % 8)))

marks = {projective(t): (t, geom.signed_arms(d,t)) for d,t in original.items() if t}
assert len(marks) == 36
nonshort = set(marks) | {d for d,t in original.items() if t}
nonshort.update(d for d in range(1,N) if d == projective(d) and absent(d,0))
assert len(nonshort) == 255

records = {}
for key,s,d,v,third,hint,x1,x2,x3,x4,donors in Struct("<IB9H").iter_unpack(raw):
    assert key not in records and donors > 0
    t, first = marks[d]
    assert key == N * min(geom.signed_arms(d,v)) + v
    assert projective(v) not in first | {d}
    assert third in first and hint in nonshort
    pair = lambda a: {projective(add(v,a)), projective(add(v,neg[a]))}
    assert hint in pair(third)
    assert sorted(set.union(*(pair(a) for a in first if a != third))) == [x1,x2,x3,x4]
    assert all(not (nonshort & pair(a)) for a in first if a != third)
    assert len({d, *first, *geom.signed_arms(d,v), projective(v),
                *(k for a in first for k in pair(a))}) == 13
    records[key] = (s,d,v)
assert len(records) == 4709

eligible = impossible = 0
predicted = set()
# Enumerate the entire 36-by-2186 domain from the original signed marks.
axis = lambda x: projective(x)
for d,(t,first) in marks.items():
    for v in range(1,N):
        hv = axis(v)
        if hv in first or hv == d or original.get(hv) == 0 or hv in marks:
            continue
        B = geom.signed_arms(d,v)
        if any(x in original and original[x] != v for x in B):
            continue
        eligible += 1
        blocked_wings = sum(bool(nonshort & {axis(add(v,x)), axis(add(v,neg[x]))}) for x in first)
        if blocked_wings >= 2:
            assert absent(d,v)
            impossible += 1
        elif blocked_wings == 1 and not absent(d,v):
            predicted.add(N * min(B) + v)
assert (eligible,impossible) == (62062,17740)
assert predicted == records.keys()
print("4709 signed antecedents, 18836 forced short entries, 17740 prior bare exclusions, "
      "zero additional unconditional signed cells")
