"""Deterministic comparison of indexed and independent modular-filtered convergents."""
from math import isqrt
from random import Random
from sympy import factorint
from indexed_norm import indexed_records,PrincipalCycle
from long_norm_check import checked_records
rng=Random(511399)
for _ in range(750):
    D=rng.randint(2,1000000);k=rng.randint(1,10000);h=10**rng.randint(3,165);factors=factorint(k)
    pc=PrincipalCycle(D,rng.choice([1,3,11,71,384])) if isqrt(D)**2!=D else None
    expect=sorted(checked_records(D,k,factors,h)) if h>=k else []
    assert sorted(indexed_records(D,k,factors,h,pc))==expect,(D,k,h)
print('Verified 750 mixed-index norm searches',flush=True)
