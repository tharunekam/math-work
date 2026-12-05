"""Recheck fixed-offset Rule 30 white/black-run barriers with O(width) bits."""
from hashlib import sha256
import json

results=[]
for K,width,start in [(1024,1039,1326),(4096,4114,5420),(16384,16401,21950)]:
    mask=(1<<width)-1
    def update(x):
        return ((x<<2)^((x<<1)|x))&mask
    x=1
    for _ in range(start):
        x=update(x)
    first=x
    positions=[]
    for _ in range(16):
        edges=[j for j in range(K,width-1) if ((x>>j)&3)==3]
        assert len(edges)>=2
        positions.append(edges[:2])
        x=update(x)
    assert x==first
    results.append(dict(K=K,width=width,start=start,period=16,
        phase0_little_endian_sha256=sha256(first.to_bytes((width+7)//8,'little')).hexdigest(),
        first_two_adjacent_pairs_by_phase=positions))
print(json.dumps(results,indent=2))
