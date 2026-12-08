"""Read the exact submitted literals, decode them, and compare every choice."""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent
path, = (root/"submission"/"proofs").glob("*.lean")
data = path.read_bytes()
lines = re.findall(rb"private theorem owner_(\d+)_(\d+) : C36 (\d+) (\d+) (\d+) (0x[0-9a-f]+) = true := by decide \+kernel",data)
records = {}
with gzip.open(root/"certificates.tsv.gz","rt") as src:
    for line in src:
        i,j,size,s = line.split()
        if int(size): assert len(s) == int(size)
        records[int(i),int(j)] = s[::-1] if int(size) else ""
order = (1,3,2,0,4,5)
seen = set()
digits = Counter()
ends = {}
for a,b,i,lo,hi,h in lines:
    assert (a,b) == (i,lo)
    i,lo,hi = map(int,(i,lo,hi))
    assert lo == ends.get(i,0) and lo < hi <= 71
    ends[i] = hi
    value = int(h,16)
    for j in range(lo,hi):
        assert (i,j) not in seen
        seen.add((i,j))
        for d in records[i,j]:
            ones = 0
            while ones < 5:
                bit = value & 1
                value >>= 1
                if not bit: break
                ones += 1
            assert order[ones] == int(d)
            digits[int(d)] += 1
    assert value == 0
assert seen == set(records) and len(records)==710
assert set(ends)==set(range(25,35)) and set(ends.values())=={71}
assert digits[0]==17481 and sum(digits.values())==758733
print(json.dumps(dict(proof_sha256=hashlib.sha256(data).hexdigest(),proof_bytes=len(data),checked_groups=len(lines),checked_first_offsets=len(seen),total_choices=sum(digits.values()),choices=dict(sorted(digits.items())),tsv_gzip_sha256=hashlib.sha256((root/'certificates.tsv.gz').read_bytes()).hexdigest()),indent=2))
