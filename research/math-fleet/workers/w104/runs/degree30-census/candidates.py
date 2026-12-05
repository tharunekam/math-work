"""Independently validate the half-field certificate and enumerate all degree-30 candidate classes."""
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
    def seeds_for(n):
        return validate_ground(json.loads((packet/f"ground{n}.json").read_text()))
    base15,base10,base6=seeds_for(15),set(seeds_for(10)),set(seeds_for(6))
    degree=30
    half=1<<15
    M=half**2-1
    singles=set()
    slots=units=passed10=passed6=0
    for s in base15:
        for t in range(half+1):
            d=s+(half-1)*t
            slots+=1
            if gcd(d,M)!=1: continue
            units+=1
            if necklace(d%1023,10,1023) not in base10: continue
            passed10+=1
            if necklace(d%63,6,63) not in base6: continue
            passed6+=1
            singles.add(necklace(d,degree,M))
    reciprocal={min(d,necklace(pow(d,-1,M),degree,M)) for d in singles}
    positives={necklace(M-1,degree,M)}
    for r in range(2,degree,2):
        if gcd(r,degree)!=2: continue
        z=1<<r
        for d in (z+1,z*z-z+1):
            positives.update((necklace(d,degree,M),necklace(pow(d,-1,M),degree,M)))
    assert len(positives)==17 and positives<=singles
    known=reciprocal&positives
    bad=sorted(reciprocal-known)
    assert (slots,units,passed10,passed6,len(singles),len(reciprocal),len(known),len(bad))==(688149,415800,108900,108900,54450,27226,9,27217)
    args.output.mkdir(parents=True,exist_ok=True)
    keys="".join(f"{d}\n" for d in bad)
    (args.output/"negative-keys.txt").write_text(keys)
    report=dict(degree=degree,slots=slots,units=units,passed_ground10=passed10,passed_ground6=passed6,dyadic_classes=len(singles),reciprocal_classes=len(reciprocal),
        positive_dyadic_classes=sorted(positives),positive_reciprocal_classes=sorted(known),negative_keys=len(bad),
        negative_keys_sha256=hashlib.sha256(keys.encode()).hexdigest())
    (args.output/"coverage.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report),flush=True)

if __name__=="__main__":
    main()
