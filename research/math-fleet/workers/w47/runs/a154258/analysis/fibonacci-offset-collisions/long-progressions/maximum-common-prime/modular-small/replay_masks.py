"""Verify all six modulus-50849 bit masks, the exceptional steps, and the exact residue fibers."""
from collections import defaultdict
from pathlib import Path
from ast import literal_eval
import hashlib
import json
import re
import sys

source = Path(sys.argv[1])
data = source.read_bytes()
text = data.decode()
m = 50849
fib = [0, 1]
while len(fib) < 91:
    fib.append(fib[-1] + fib[-2])
assert literal_eval(re.search(r"fibValues : Array Nat := #(\[.*?\])", text).group(1)) == fib
points = sorted({fib[s] + fib[t] ** 2 for s in range(2, 91) for t in range(2, 46)})
buckets = defaultdict(list)
for x in points:
    buckets[x % m].append(x)
ss = text.split("private def slots", 1)[1].split("private def lookup", 1)[0]
slots = {int(i):literal_eval(v) for i,v in re.findall(r"^  \| (\d+) => (\[.*\])$",ss,re.M)}
assert all(r % 257 == i for i,pairs in slots.items() for r,_ in pairs)
assert dict((r,b) for pairs in slots.values() for r,b in pairs) == dict(buckets)
ivs = {int(i):int(v) for i,v in re.findall(r"^  \| (\d+) => (\d+)$",text.split("def inverse",1)[1].split("def wheel",1)[0],re.M)}
assert ivs == {k:pow(k,-1,m) for k in range(1,7)}
wheels = {int(i):int(v,16) for i,v in re.findall(r"^  \| (\d+) => 0x([0-9a-f]+)$",text.split("def wheel",1)[1].split("def extra",1)[0],re.M)}
for k,inv in ivs.items():
    w = sum(1 << ((r*inv) % m) for r in buckets)
    assert wheels[k] == (w | (w << m))
limit = (1 << m) - 1
assert int(re.search(r"def limitMask : Nat := 0x([0-9a-f]+)",text).group(1),16) == limit
spare = {int(k):int(v) for k,v in re.findall(r"^  \| (\d+) => (\d+)$",text.split("def extra",1)[1].split("def limitMask",1)[0],re.M)}
computed = {}
for r in buckets:
    eligible = limit
    for k, inv in ivs.items():
        eligible &= wheels[k] >> ((r * inv) % m)
    assert eligible & 1
    extra = eligible ^ 1
    assert extra.bit_count() <= 1
    if extra:
        computed[r] = extra.bit_length()-1
assert computed == spare
compared = 0
for x in points:
    for d in {0, spare.get(x%m,0)}:
        for y in buckets[(x+d)%m]:
            assert y <= x or x + 30_000_000 < y
            compared += 1
print(json.dumps({"data_sha256":hashlib.sha256(data).hexdigest(),"positive_index_pairs":89*44,
      "distinct_shifts":len(points),"modulus":m,"occupied_residues":len(buckets),
      "inverses":ivs,"nonzero_start_step_pairs":len(spare),"distinct_nonzero_steps":len(set(spare.values())),
      "exceptional_start_steps":dict(sorted(spare.items())),"exact_fiber_checks":compared},indent=2))
