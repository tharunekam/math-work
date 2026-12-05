"""Check the exact factorial exponent phases for small candidate periods, without forming the powers."""
from hashlib import sha256
from math import factorial
from pathlib import Path
import json

count=0
for p in range(1,257):
    phase=pow(2,factorial(p),p)
    for n in range(p,p+17):
        assert pow(2,factorial(n),p)==phase
        # The eventual residue is the idempotent which is zero at the
        # two-primary component and one at the odd component.
        odd=p
        while odd%2==0:
            odd//=2
        assert phase%(p//odd)==0 and phase%odd==1%odd
        count+=1
src=Path(__file__).resolve().parent.parent / 'w51-rule30-20261205t0202z' / 'lean' / 'Rule30FactorialScales.lean'
print(json.dumps({'proof_source_sha256':sha256(src.read_bytes()).hexdigest(),
                  'moduli':256,'residue_comparisons':count,
                  'lean_kernel_checked':False},indent=2))
