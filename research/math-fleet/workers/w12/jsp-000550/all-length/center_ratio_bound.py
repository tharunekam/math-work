#!/usr/bin/env python3
"""Certify (lcm(1,...,k)/k)^(1/k)<25/9 for every k using two 1962 prime estimates."""
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path

from denominator_six_certificate import exp_upper


def certify():
    N=80000
    c_theta=Fraction(101624,100000)
    c_square=Fraction(142620,100000)
    assert 280**2<=N
    assert exp_upper(c_theta+c_square/280)<Fraction(25,9)
    event=[0]*(N+1)
    sieve=bytearray(b'\x01')*(N+1)
    sieve[0:2]=b'\x00\x00'
    for p in range(2,N+1):
        if not sieve[p]:
            continue
        if p*p<=N:
            sieve[p*p::p]=bytes((N-p*p)//p+1)
        power=p
        while power<=N:
            assert not event[power]
            event[power]=p
            power*=p
    L=1
    blocks=0
    digest=hashlib.sha256()
    lo=1
    while lo<=N:
        hi=min(N,lo+max(1,lo//250)-1)
        for v in range(lo,hi+1):
            if event[v]:
                L*=event[v]
        assert L*9**lo < lo*25**lo,(lo,hi)
        digest.update(f'{lo} {hi} '.encode())
        digest.update(L.to_bytes((L.bit_length()+7)//8,'big'))
        blocks+=1
        lo=hi+1
    return dict(all_passed=True,bound='25/9',cutoff=N,blocks=blocks,block_sha256=digest.hexdigest(),
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())

if __name__=='__main__':
    print(json.dumps(certify(),indent=2))
