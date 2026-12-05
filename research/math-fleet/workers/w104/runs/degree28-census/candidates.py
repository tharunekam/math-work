"""Independently validate the half-field certificate and enumerate all degree-28 candidate classes."""
from pathlib import Path
import argparse
import hashlib
import json
from math import gcd

def packed_multiply(x, y, polynomial, q):
    v = 0
    while y:
        if y & 1:
            v ^= x
        y >>= 1
        x <<= 1
        if x & q:
            x ^= polynomial
    return v

def packed_power(x, d, polynomial, q):
    v = 1
    while d:
        if d & 1:
            v = packed_multiply(v, x, polynomial, q)
        d >>= 1
        if d:
            x = packed_multiply(x, x, polynomial, q)
    return v

def necklace(x, n, M):
    return min((x << j) % M for j in range(n))

def validate_ground(c):
    n = c["degree"]
    q = 1 << n
    mask = q - 1
    poly, gen = c["modulus"], c["generator"]
    e, logs = [], {}
    v = 1
    for i in range(mask):
        assert v and v not in logs
        e.append(v)
        logs[v] = i
        v = packed_multiply(v, gen, poly, q)
    assert v == 1
    found = set()
    for d, y, *xs in c["excluded"]:
        assert d not in found and d == necklace(d, n, mask) and len(xs) == 3
        assert len({v for x in xs for v in (x,x^1)}) == 6
        assert all((packed_power(x,d,poly,q)^packed_power(x^1,d,poly,q)) == y for x in xs)
        found.add(d)
    for d, maximum, length in c["seeds"]:
        assert d not in found and d == necklace(d,n,mask)
        assert len({(d << j)%mask for j in range(n)}) == length
        counts=[0]*q
        for x in range(0,q,2):
            y=(e[(logs[x]*d)%mask] if x else 0)^e[(logs[x^1]*d)%mask]
            counts[y]+=2
        assert max(counts)==maximum and maximum<=4
        found.add(d)
    expected={necklace(d,n,mask) for d in range(1,mask) if gcd(d,mask)==1}
    assert expected == found
    return [r[0] for r in c["seeds"]]

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    packet=Path(__file__).resolve().parent
    c=json.loads((packet/"ground14.json").read_text())
    seeds=validate_ground(c)
    degree=28
    half=1<<14
    M=half**2-1
    singles=set()
    slots=0
    units=0
    passes_ground4=0
    for s in seeds:
        for j in range(half+1):
            d=s+(half-1)*j
            slots+=1
            if gcd(d,M)!=1: continue
            units+=1
            if d%15 in [1,2,4,8]: continue
            passes_ground4+=1
            singles.add(necklace(d,degree,M))
    reciprocal={min(d,necklace(pow(d,-1,M),degree,M)) for d in singles}
    k=7
    d=(1<<(2*k))+(1<<k)+1
    positives={necklace(v,degree,M) for v in (M-1,d,pow(d,-1,M))}
    assert len(positives)==3 and positives<=singles
    known=reciprocal&positives
    bad=sorted(reciprocal-known)
    assert (slots,units,passes_ground4,len(singles),len(reciprocal),len(known),len(bad))==(213005,163072,81536,40768,20386,2,20384)
    args.output.mkdir(parents=True,exist_ok=True)
    keys="".join(f"{d}\n" for d in bad)
    (args.output/"negative-keys.txt").write_text(keys)
    report=dict(degree=degree,slots=slots,units=units,passed_ground4=passes_ground4,dyadic_classes=len(singles),reciprocal_classes=len(reciprocal),
        positive_dyadic_classes=sorted(positives),positive_reciprocal_classes=sorted(known),negative_keys=len(bad),
        negative_keys_sha256=hashlib.sha256(keys.encode()).hexdigest())
    (args.output/"coverage.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report),flush=True)

if __name__=="__main__":
    main()
