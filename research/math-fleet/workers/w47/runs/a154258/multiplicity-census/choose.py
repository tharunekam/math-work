"""Generate independent finite witness lists achieving the exact distinct-prime thresholds."""
import json
import sys
from pathlib import Path
from math import isqrt


def choose(high, cutoffs):
    primes = bytearray([1])*(high+1)
    primes[:3] = bytes(3)
    for q in range(2,isqrt(high)+1):
        if q==2 or primes[q]:
            primes[q*q::q] = bytes((high-q*q)//q+1)
    packed = bytearray((high+8)//8)
    for p,hit in enumerate(primes):
        if hit: packed[p//8] |= 1 << (p%8)
    primebits = int.from_bytes(packed,"little")
    f=[0,1]
    while f[-1]<high: f.append(f[-1]+f[-2])
    pairs={}
    for s in range(2,len(f)):
        for t in range(2,len(f)):
            d=f[s]+f[t]**2
            if d+3<=high and (f[s]%2 or f[t]%2): pairs.setdefault(d,(s,t))
    cap=(1<<(high+1))-1
    targets=[cap^((1<<lo)-1) for lo in cutoffs]
    layers=[cap]+[0]*len(targets)
    candidates={d:(primebits<<d)&cap for d in pairs}
    picked=[]
    while True:
        missing=0
        for j,goal in enumerate(targets,1): missing |= goal & ~layers[j]
        if not missing: break
        d=max(candidates,key=lambda k: ((candidates[k]&missing).bit_count(),-k))
        mask=candidates.pop(d)
        if not mask&missing: raise ValueError("unattainable lower bound")
        picked.append(d)
        for j in range(len(targets),0,-1): layers[j] |= layers[j-1]&mask
    return sorted((d,*pairs[d]) for d in picked)


if __name__=="__main__":
    high=int(sys.argv[1])
    cutoffs=[int(x) for x in sys.argv[2:]]
    rows=choose(high,cutoffs)
    print(json.dumps({"high":high,"cutoffs":cutoffs,"rows":rows},separators=(",",":")))
