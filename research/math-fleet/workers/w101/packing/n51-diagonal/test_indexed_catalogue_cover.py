"""Compare indexed candidates and two-or-more exact cover with subset DP."""
from pathlib import Path
import random
import subprocess
import sys
import tempfile

def encode(masks):
    result=bytearray()
    previous=0
    for m in sorted(masks):
        value=m-previous
        previous=m
        while value>=128:
            result.append((value&127)|128)
            value>>=7
        result.append(value)
    return result

rng=random.Random(1047721)
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)/"cases.delta"
    for case in range(12):
        masks=set(rng.sample(range(1,1<<13),1800 if case%3==0 else 50))
        if case%2==0:
            masks.update([0b11,0b111100])
        path.write_bytes(encode(masks))
        out=subprocess.check_output([sys.argv[1],str(path),"4","13","20"],text=True)
        for line in out.splitlines():
            n,limit,nodes,tests,status,*parts=line.split()
            n=int(n)
            full=(1<<n)-1
            valid=[m for m in masks if m<full]
            possible={0}
            for m in valid:
                possible.update({s|m for s in possible if not s&m})
            assert (status=="WITNESS")== (full in possible),(case,n,status)
            assert status in {"WITNESS","EXHAUSTED"}
            if parts:
                used=0
                for part in parts:
                    m=int(part,16)
                    assert m in masks and not used&m
                    used|=m
                assert used==full and len(parts)>=2
    print("12 deterministic sparse/dense catalogues agree with independent exact-cover DP")
