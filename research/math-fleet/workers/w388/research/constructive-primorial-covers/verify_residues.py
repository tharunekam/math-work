"""Check ordinary residue rows, arithmetic progression by arithmetic progression.

The generator uses a parity-compressed board. This verifier accepts no generator
output other than the ordinary residue vector, the stated prime cutoff and the
claimed interval. It regenerates primes by division against earlier primes.
"""
from hashlib import sha256
from itertools import count
from math import isqrt
from pathlib import Path
import argparse
import json

def first_primes(n):
    ps = []
    for candidate in count(2):
        root = isqrt(candidate)
        for p in ps:
            if p > root:
                break
            if candidate % p == 0:
                break
        if ps and p <= root and candidate % p == 0:
            continue
        ps.append(candidate)
        if len(ps) == n:
            return ps

def verify(record):
    residues = record["residues"]
    primes = first_primes(record["prime_count"])
    gap = record["gap"]
    assert record["last_prime"] == primes[-1]
    assert record["covered_interval"] == [1,gap-1]
    assert len(primes) == len(residues)
    assert all(type(r) is int and 0 <= r < p for p,r in zip(primes,residues))
    owner = [0] * (gap+1)
    # Each assignments also has to spare both shifted boundary sites.
    for p,r in zip(primes,residues):
        assert r != 0 and gap % p != r
        for i in range(r,gap,p):
            if not owner[i]:
                owner[i]=p
    assert owner[0]==owner[gap]==0 and all(owner[1:gap])
    row = dict(zip(primes,residues))
    assert all(i % owner[i] == row[owner[i]] for i in range(1,gap))
    packed = b"".join(p.to_bytes(4,"little") for p in owner[1:gap])
    return {"n":len(primes),"p_n":primes[-1],"gap":gap,
            "verified_covered_sites":gap-1,"boundary_survivors":[0,gap],
            "first_owner_sha256_le32":sha256(packed).hexdigest(),
            "essential_generator":False}

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("certificates",type=Path)
    args=parser.parse_args()
    rows=json.loads(args.certificates.read_bytes())
    output={"verified":True,"method":"exact integer ordinary classes, regenerated primes and every site checked",
            "source_sha256":sha256(args.certificates.read_bytes()).hexdigest(),
            "checks":[verify(x) for x in rows]}
    print(json.dumps(output,indent=2))
