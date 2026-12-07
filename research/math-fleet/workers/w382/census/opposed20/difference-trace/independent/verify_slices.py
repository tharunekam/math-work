"""Check independently reconstructed binary slices of the full sorted trace."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import struct
import sys

receipt=json.loads((Path(__file__).parent/"slice-receipts.json").read_bytes())
samples={int(k):v for k,v in receipt["ranges"].items() if k!="all"}
hashes={k:sha256() for k in samples}
three=sha256()
pilot=sha256()
counts=Counter()
total=0
previous=(-1,-1)
reverse=[int(f"{i:011b}"[::-1],2) for i in range(2048)]
with Path(sys.argv[1]).open("rb") as stream:
    while page:=stream.read(16*32768):
        for left,right in struct.iter_unpack("<QQ",page):
            assert previous<(left,right)
            previous=(left,right)
            key=right>>23
            border=(reverse[key&2047]<<11)|reverse[key>>11]
            if border in samples:
                pair=struct.pack("<QQ",left,right)
                hashes[border].update(pair);three.update(pair);counts[border]+=1
            if border<65536:
                pilot.update(struct.pack("<QQ",left,right));total+=1
for k,r in samples.items():
    assert counts[k]==r["pairs"] and hashes[k].hexdigest()==r["sha256"]
assert sum(counts.values())==receipt["ranges"]["all"]["pairs"]
assert three.hexdigest()==receipt["ranges"]["all"]["sha256"]
assert total==receipt["prefix_0_65536"]["nr"]
assert pilot.hexdigest()==receipt["prefix_0_65536"]["canonical_sha256"]
print(json.dumps({"three_borders":dict(counts),"three_sha256":three.hexdigest(),
                  "first_65536_pairs":total,"first_65536_sha256":pilot.hexdigest()}))
