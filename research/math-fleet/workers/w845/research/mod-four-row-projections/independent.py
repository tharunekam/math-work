"""Check completeness by an independent, uncleared partition-kernel matrix."""
import itertools
import json
import math
import sys
from pathlib import Path

p = Path(__file__).resolve().parent
record = json.loads((p/"certificate.json").read_text())
T = record["period"]

# Obtain prefix parity by formal inversion of D, independently of restricted partition DP.
divisor = {0}
for w in range(1,10):
    divisor ^= {k+w for k in divisor}
parity = [1]
for n in range(1,T+1):
    parity.append(sum(parity[n-i] for i in divisor if 0<i<=n) % 2)
kernel = []
v = 0
for c in parity:
    v = (v << 1) | c
    kernel.append(v)
assert sum(parity[1:]) == record["odd_sites"]

def primal(weights,stop):
    # Free impulse at k changes the second bit in output n by parity[n-k].
    free_sites = sum(1 << k for k in range(1,stop+1) if any(k%w==0 for w in weights))
    pivots = {}
    for n in range(1,stop+1):
        if parity[n]:
            continue
        row = kernel[n] & free_sites
        while row:
            k = row.bit_length()-1
            if k not in pivots:
                pivots[k] = row
                break
            row ^= pivots[k]
        if not row:
            return n,len(pivots)
    return None,len(pivots)

def tuple_label(label):
    return tuple(int(s.strip()) for s in label.strip("()").split(","))

for label,g in record["minimal_positive_avoiding_one"].items():
    w=tuple_label(label)
    bad,rank=primal(w,T)
    assert bad is None and rank==T-record["odd_sites"]
    assert g["rank"]==sum(not any(k%v==0 for v in w) for k in range(1,T+1))

unsigned=[1]+[0]*T
for w in range(1,10):
    for j in range(w,T+1):
        unsigned[j]+=unsigned[j-w]
for label,c in record["maximal_negative"].items():
    w=tuple_label(label)
    bad=c["first_failure"]
    assert primal(w,bad)[0]==bad
    dual=c["dual_indices"]
    assert len(dual)==len(set(dual)) and max(dual)==bad
    assert all(not any(k%v==0 for v in w) for k in dual)
    bits=set()
    for n in dual:
        bits.symmetric_difference_update(n-d for d in divisor if 1<=n-d<=T)
    assert not any(parity[k] for k in bits)
    baseline=sum((unsigned[n-d]//2) for n in dual for d in divisor if d<=n)
    flip=c["first_row_minus_at"]
    if flip:
        baseline+=sum(n in (flip,flip+1) for n in dual)
    assert baseline%2==1

print("independent uncleared ranks", T-record["odd_sites"],"for all three minimal free sets")
print("independent first failures", sorted(c["first_failure"] for c in record["maximal_negative"].values()))
print("explicit dual witnesses verified",len(record["maximal_negative"]))

blocks=json.loads((p/"blocks.json").read_text())
for label,cuts in blocks.items():
    w=tuple_label(label)
    assert cuts[0]==0 and cuts[-1]==T
    for start,stop in zip(cuts,cuts[1:]):
        assert start<stop
        free_sites=sum(1<<k for k in range(start+1,stop+1) if any(k%v==0 for v in w))
        base={}
        for n in range(start+1,stop+1):
            if parity[n]:continue
            v=kernel[n]&free_sites
            while v:
                k=v.bit_length()-1
                if k not in base:
                    base[k]=v
                    break
                v^=base[k]
            assert v
    print("block verification",w,len(cuts)-1,max(b-a for a,b in zip(cuts,cuts[1:])))
