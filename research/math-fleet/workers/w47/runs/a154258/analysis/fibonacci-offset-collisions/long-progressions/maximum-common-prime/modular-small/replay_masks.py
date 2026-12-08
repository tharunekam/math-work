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
slots = {}
for g in range(17):
    page = (source.parent/f"PositiveMaskBucket{g:02}.lean").read_text()
    for i,v in re.findall(r"^  \| (\d+) => (\[.*\])$",page,re.M):
        slots[g*16+int(i)] = literal_eval(v)
    assert f"| {g} => bucketPage{g:02} (n%16)" in text
assert all(r % 257 == i for i,pairs in slots.items() for r,_ in pairs)
assert dict((r,b) for pairs in slots.values() for r,b in pairs) == dict(buckets)
ivs = {int(i):int(v) for i,v in re.findall(r"^  \| (\d+) => (\d+)$",text.split("def inverse",1)[1].split("def wheel",1)[0],re.M)}
assert ivs == {k:pow(k,-1,m) for k in range(1,7)}
wheels = {}
for k in range(1,7):
    word = (source.parent/f"PositiveMaskWord{k}.lean").read_text()
    wheels[k] = int(re.search(r"def word"+str(k)+r" : Nat := 0x([0-9a-f]+)",word).group(1),16)
    assert f"| {k} => word{k}" in text
for k,inv in ivs.items():
    w = sum(1 << ((r*inv) % m) for r in buckets)
    assert wheels[k] == (w | (w << m))
limit = (1 << m) - 1
assert int(re.search(r"def limitMask : Nat := 0x([0-9a-f]+)",text).group(1),16) == limit
spare = dict(literal_eval(re.search(r"private def exceptionalPairs : List \(Nat × Nat\) := (\[.*\])",text).group(1)))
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
print(json.dumps({"data_sha256":hashlib.sha256(data).hexdigest(),
      "index_source_sha256":{q.name:hashlib.sha256(q.read_bytes()).hexdigest() for q in sorted([*source.parent.glob("PositiveMaskBucket*.lean"),*source.parent.glob("PositiveMaskWord*.lean")])},"positive_index_pairs":89*44,
      "distinct_shifts":len(points),"modulus":m,"occupied_residues":len(buckets),
      "inverses":ivs,"nonzero_start_step_pairs":len(spare),"distinct_nonzero_steps":len(set(spare.values())),
      "exceptional_start_steps":dict(sorted(spare.items())),"exact_fiber_checks":compared},indent=2))
