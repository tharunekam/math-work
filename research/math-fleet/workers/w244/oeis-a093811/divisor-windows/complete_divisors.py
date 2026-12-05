"""Recover the exact q < 10**9 H4 mass of each supplied sweep leader.

Sympy proposes factorizations; recursively verified Lucas primality certificates
prove every prime used. All subsequent products, sums, and integer comparisons
use elementary integer arithmetic. The JSON is sufficient to replay the check.
"""
import argparse
import json
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
import sympy

@lru_cache(maxsize=None)
def factors(n):
    values = {int(p):int(a) for p,a in sympy.factorint(n).items()}
    assert prod(p**a for p,a in values.items()) == n
    return values

def certify(p, certificates):
    if p in certificates:
        return
    if p == 2:
        certificates[p] = {}
        return
    fs = factors(p-1)
    witnesses = {}
    for q in fs:
        certify(q, certificates)
        a = 2
        while pow(a,p-1,p) != 1 or gcd(pow(a,(p-1)//q,p)-1,p) != 1:
            a += 1
            assert a < p
        witnesses[q] = a
    certificates[p] = {'factors':fs,'witnesses':witnesses}

def divisors(fs, cutoff):
    ds = [1]
    for p, e in fs.items():
        base = list(ds)
        for i in range(1, e+1):
            pp = p**i
            if pp >= cutoff:
                break
            ds.extend(d*pp for d in base if d*pp < cutoff)
    assert len(ds) == len(set(ds))
    return sorted(ds)

def digit_product(n):
    return prod(int(c) for c in str(n))

def main():
    args=argparse.ArgumentParser()
    args.add_argument('sweep',type=Path)
    args.add_argument('json',type=Path)
    args.add_argument('--count',type=int,default=6)
    opt=args.parse_args()
    raw=opt.sweep.read_text().splitlines()
    header=dict(term.split('=') for term in raw[0].split())
    max_q, k = int(header['max_q']),int(header['K'])
    certs, rows = {}, []
    for line in raw[1:1+opt.count]:
        n, expected, _, _=map(int,line.split())
        fs=factors(n)
        for p in fs: certify(p,certs)
        ds=divisors(fs,10**9)
        found=[(q,digit_product(n//q)) for q in ds]
        assert sum(w for q,w in found if q<=max_q)==expected
        total=sum(w for _,w in found)
        margin=3757*9**k-3000*total
        rows.append(dict(n=str(n),factors=fs,cofactors=len(ds),positive_terms=sum(w>0 for _,w in found),
                         partial=str(expected),total=str(total),integer_margin=str(margin),
                         top=sorted(found,key=lambda x:-x[1])[:8]))
    opt.json.write_text(json.dumps({'header':header,'records':rows,'prime_certificates':certs},indent=2)+'\n')
    print(k,opt.sweep.name,'records',len(rows),'first',rows[0]['n'],rows[0]['total'],rows[0]['integer_margin'],flush=True)
if __name__=='__main__':
    main()
