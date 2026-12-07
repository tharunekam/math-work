"""Check exact local densities by independent mask inclusion-exclusion for every saved cutoff."""
import argparse
import json
from math import isqrt, prod
from pathlib import Path

def prime(p):
    return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))

def verify(row):
    ds = [x[0] for x in row["indices"]]
    size = 1 << len(ds)
    cutoffs = {x["last_prime"]: x for x in row["thresholds"]}
    avoid = [1]*size
    denominator = modulus = 1
    first = None
    for p in filter(prime,range(3,max(cutoffs)+1,2)):
        local = [0]*size
        for x in range(1,p):
            hits = sum(1 << i for i,d in enumerate(ds) if (x*x-d)%p == 0)
            assert hits.bit_count() <= 1
            local[hits] += 1
        for forbidden in range(size):
            avoid[forbidden] *= sum(n for mask,n in enumerate(local) if n and not (mask & forbidden))
        denominator *= p-1
        modulus *= p
        covered = sum((-1)**s.bit_count()*n for s,n in enumerate(avoid))
        if covered and first is None:
            first = (p,covered,denominator)
        if p in cutoffs:
            item = cutoffs[p]
            assert covered == int(item["all_composite_classes"])
            assert denominator == int(item["unit_classes"])
            assert modulus == int(item["modulus"])
            assert 10**6*covered//denominator == item["certified_covered_per_million_lower"]
    saved = row["first_cover"]
    assert first == (saved["p"],int(saved["n"]),int(saved["den"]))
    opt = row["optimum"]
    primes = opt["primes"]
    assert primes == list(filter(prime,range(3,primes[-1]+1,2)))
    assert len(primes) == len(ds) and prod(primes) == opt["modulus"]
    choices = [[(u,next((j for j,d in enumerate(ds) if (u*u-d)%p==0),None))
                for u in range(1,p)] for p in primes]
    def visit(i,a,M,mask):
        if i==len(primes):
            if mask==size-1:
                yield a
            return
        p = primes[i]
        inv = pow(M,-1,p)
        for u,j in choices[i]:
            if j is not None and not mask & (1<<j):
                yield from visit(i+1,a+M*((u-a)*inv%p),M*p,mask | (1<<j))
    classes = sorted(visit(0,0,1,0))
    assert len(classes)==len(set(classes))==opt["count"]==first[1]
    assert classes[0]==opt["min_residue"]
    assert next(filter(prime,classes))==opt["smallest_prime_representative"]
    print(row["input_offset"],denominator,covered,first,opt["min_residue"])

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt",type=Path)
    for item in json.loads(parser.parse_args().receipt.read_bytes()):
        verify(item)
