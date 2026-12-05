"""Exhaust least Boolean periods through 14 and check physical light-cone decoding."""
from argparse import ArgumentParser
from pathlib import Path
import hashlib
import json
from random import Random

parser=ArgumentParser()
parser.add_argument("--verify",type=Path,required=True)
folder=parser.parse_args().verify
files=["W51PhaseRecognition.lean","W51SpatialDecode.lean"]
checked={n:hashlib.sha256((folder/n).read_bytes()).hexdigest() for n in files}
periods=[]
for p in range(2,15):
    distribution={}
    mask=(1<<p)-1
    def rotate(word,i):
        return ((word>>i)|(word<<(p-i)))&mask
    for w in range(1<<p):
        rotations={rotate(w,i) for i in range(p)}
        if len(rotations)!=p:
            continue
        width=next(j for j in range(1,p) if len({r%2**j for r in rotations})==p)
        distribution[width]=distribution.get(width,0)+1
    assert max(distribution)==p-1
    assert len({rotate(1,i)%(1<<(p-1)) for i in range(p)})==p
    if p>=3: assert (rotate(1,1)^rotate(1,2))%(1<<(p-2))==0
    periods.append({"p":p,"least_words":sum(distribution.values()),"recognition_bits_distribution":distribution})
rng=Random(0x5151)
checked_cones=0
for L in range(16):
    mask=(1<<(2*L+1))-1
    for j in range(64):
        middle=rng.getrandbits(2*L+1)
        position=L+17
        def sample():
            background=rng.getrandbits(2*position+7)
            return (background&~(mask<<17))|(middle<<17)
        first,other=sample(),sample()
        for k in range(L+1):
            assert ((first>>position)^(other>>position))&1==0
            checked_cones+=1
            first=(first<<1)^(first|(first>>1))
            other=(other<<1)^(other|(other>>1))
print(json.dumps({"source_sha256":checked,"least_words":sum(v["least_words"] for v in periods),
    "periods":periods,"independent_cone_checks":checked_cones},sort_keys=True))
