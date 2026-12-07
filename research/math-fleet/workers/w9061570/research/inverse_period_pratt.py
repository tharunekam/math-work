"""Construct and check full Lucas primality certificates for saved repunit factorizations."""
import argparse
import json
from math import gcd, prod
from pathlib import Path
from sympy import factorint

def make(p, certificates):
    if p == 2 or p in certificates:
        return
    factors = {int(q): int(e) for q, e in factorint(p - 1).items()}
    assert prod(q**e for q, e in factors.items()) == p - 1
    for q in factors:
        make(q, certificates)
    for a in range(2, p):
        if pow(a, p - 1, p) == 1 and all(
            gcd(pow(a, (p - 1)//q, p) - 1, p) == 1 for q in factors
        ):
            certificates[p] = [a, factors]
            return
    raise ValueError(f"no generator modulo {p}")

def verify(p, certificates, verified):
    if p in verified:
        return
    a, pairs = certificates[str(p)]
    factors = {int(q):e for q,e in pairs.items()}
    assert 1 < a < p and prod(q**e for q,e in factors.items()) == p - 1
    assert all(2 <= q < p and e > 0 for q,e in factors.items())
    for q in factors:
        verify(q, certificates, verified)
    assert pow(a,p-1,p) == 1
    assert all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in factors)
    verified.add(p)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('rows');parser.add_argument('output')
    args=parser.parse_args()
    rows=[json.loads(t) for t in Path(args.rows).read_text().splitlines()]
    certs={}
    for row in rows:
        for q in row['factorization']:
            make(int(q),certs)
    path=Path(args.output)
    path.write_text(json.dumps(certs,sort_keys=True,separators=(',',':'))+'\n')
    verified={2}; saved=json.loads(path.read_text())
    for row in rows:
        f={int(q):e for q,e in row['factorization'].items()}
        assert prod(q**e for q,e in f.items()) == 10**row['period'] - 1
        for q in f:
            verify(q,saved,verified)
    print(f"{len(rows)} repunit factorizations; {len(verified)} primes with recursive Lucas proofs; largest prime {max(verified)}")
if __name__=='__main__':main()
