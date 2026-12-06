"""Reconstruct each boundary trace one causal bit at a time. Independently test its arithmetic itinerary."""
from itertools import product
import json

def step(n):
    return (n >> 1) ^ (n | (n << 1))

def at(n,t):
    for _ in range(t):
        n=step(n)
    return n & 1

def code(word):
    n=0
    for j,bit in enumerate(word):
        if at(n,j)!=bit:
            n|=1<<j
    return n

def block(n):
    c=(n>>1)&1
    x=3*n+(-1 if c else 1)
    assert x>0
    d=(x & -x).bit_length()-1
    for _ in range(d+1):
        n=step(n)
    return (d,c),n

alphabet=list(product((3,5,7),(0,1)))
count=0
largest=0
for m in (0,1,2,3):
    for bs in product(alphabet,repeat=m):
        prefix=[]
        for d,c in bs:
            prefix.extend((1-(i%2) if c else 1) for i in range(d))
            prefix.append(c)
        for suffix in product((0,1),repeat=3):
            word=prefix+list(suffix)
            n=code(word)
            assert n<2**len(word)
            assert all(at(n,j)==v for j,v in enumerate(word))
            y=n
            for expected in bs:
                actual,y=block(y)
                assert actual==expected
            assert all(at(y,j)==v for j,v in enumerate(suffix))
            count+=1
            largest=max(largest,n)
for c,t in product((0,1),repeat=2):
    represented={}
    for n in range(1,2**10):
        a,y=block(n)
        if a!=(3,c):
            continue
        b,z=block(y)
        if b==(3,t):
            key=(at(z,0),at(z,1))
            assert key not in represented
            represented[key]=n
    assert len(represented)==4
print(json.dumps(dict(coded_windows=count,largest_seed=largest,exhaustive_two_block_windows=16,
                      two_block_precision=10,methods=["triangular reconstruction","direct Rule 30 evolution","exact valuation"]),sort_keys=True))
