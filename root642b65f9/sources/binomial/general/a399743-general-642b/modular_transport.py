"""Check binomial transport and exact core congruences in a finite reproducible panel."""
from itertools import chain
import json
from math import comb, isqrt
from pathlib import Path

def fib_pair(n, p):
    if n == 0:
        return 0, 1
    a, b = fib_pair(n // 2, p)
    c, d = a * (2*b-a) % p, (a*a+b*b) % p
    return (d, (c+d) % p) if n % 2 else (c, d)

def lucas(n, k, p):
    value = 1
    while n or k:
        n, ni = divmod(n, p)
        k, ki = divmod(k, p)
        if ki > ni:
            return 0
        value = value * comb(ni, ki) % p
    return value

def isprime(p):
    return p > 1 and all(p % a for a in range(2,isqrt(p)+1))

record = json.loads((Path(__file__).parent/'row147-witness51.json').read_text())
signed = list(chain(((i,1) for i in record['positive_positions']),
                    ((i,-1) for i in record['negative_positions'])))
assert len(signed) == len(set(i for i,_ in signed)) == 51
family = []
for p in range(11, 500):
    if not isprime(p):
        continue
    chi = 1 if pow(5, (p-1)//2, p)==1 else -1
    n = 2*p+1
    active = [(k,comb(n,k)%p) for k in range(n+1) if comb(n,k)%p]
    assert active == [(0,1),(1,1),(p,2),(p+1,2),(2*p,1),(2*p+1,1)]
    assert fib_pair(n,p)[0] == (2 if chi==1 else 1)
    assert all(v == fib_pair(n,p)[0] for v in range(-8,9) if v%p==fib_pair(n,p)[0])
    if p > 147:
        for e in range(1,8):
            scale = p**e
            target = fib_pair(147*scale,p)[0]
            shifted = sum(chi**e*sign*lucas(147*scale, j*scale, p) for j,sign in signed)%p
            assert shifted == target
    family.append((p,chi))
print(json.dumps({'primes_2p_plus_1_checked':len(family),'range':[family[0][0],family[-1][0]],'split':sum(chi==1 for _,chi in family),'inert':sum(chi==-1 for _,chi in family),'scaled_51_term_modular_witnesses_checked':7*sum(p>147 for p,_ in family),'exponents':[1,7]},indent=2))
