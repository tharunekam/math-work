"""Check all proper factors and prove the residual primes by trial division through their square roots."""

import argparse
from collections import defaultdict
from hashlib import sha256
import json
from math import comb, isqrt
from pathlib import Path


def check(certificate_file, witness_file):
    cert = json.loads(certificate_file.read_bytes())
    witness = json.loads(witness_file.read_bytes())
    n = cert["n"]
    assert n == witness["n"]
    fibs = [0, 1]
    while fibs[-1] <= n:
        fibs.append(fibs[-1] + fibs[-2])
    cats = [1]
    while cats[-1] <= n:
        t = len(cats)
        cats.append(comb(2*t, t) // (t+1))
    offsets = defaultdict(list)
    for s, f in enumerate(fibs):
        for t, c in enumerate(cats):
            shift=f+c
            if s>=2 and t>=1 and shift<=n-3:
                offsets[shift].append((s,t))
    labels = dict(cert["offset_certificate"])
    assert len(labels)==len(cert["offset_certificate"]) and set(labels)==set(offsets)
    prime_rows=[]
    for shift,label in labels.items():
        residual=n-shift
        if label=="prime":
            prime_rows.extend((residual,s,t) for s,t in offsets[shift])
        else:
            assert 2<=label<residual and residual%label==0
    assert sorted(prime_rows)==sorted((v["p"],v["s"],v["t"]) for v in witness["representations"])
    assert len(prime_rows)==witness["a(n)"]
    limit=max(isqrt(p) for p,_,_ in prime_rows)
    prime=bytearray(b'\x01')*(limit+1)
    prime[:2]=b'\x00\x00'
    for d in range(2,isqrt(limit)+1):
        if prime[d]:
            prime[d*d::d]=b'\x00'*((limit-d*d)//d+1)
    tests=[]
    for p,s,t in prime_rows:
        assert p>=3 and p%2==1
        count=0
        for q in range(2,isqrt(p)+1):
            if prime[q]:
                assert p%q
                count+=1
        tests.append(dict(p=p,s=s,t=t,divisor_limit=isqrt(p),prime_trial_divisions=count))
    return dict(n=n,computed_count=len(prime_rows),distinct_eligible_offsets=len(offsets),
                distinct_factor_witnesses=sum(type(v)==int for v in labels.values()),
                eligible_index_pairs=sum(map(len,offsets.values())),limit_fib_index=len(fibs)-1,
                limit_catalan_index=len(cats)-1,prime_witnesses=tests,
                certificate_sha256=sha256(certificate_file.read_bytes()).hexdigest(),
                witnesses_sha256=sha256(witness_file.read_bytes()).hexdigest())


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate",type=Path)
    parser.add_argument("witnesses",type=Path)
    a=parser.parse_args()
    print(json.dumps(check(a.certificate,a.witnesses),indent=2))
