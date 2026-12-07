"""Verify the fixed exponent over all primes in the s=5 depth theorem."""
from math import isqrt

limit = 9**8 // 16
prime = bytearray([1]) * (limit + 1)
prime[:2] = bytes(2)
for q in range(2, isqrt(limit)+1):
    if prime[q]:
        prime[q*q::q] = bytes((limit-q*q)//q + 1)
hits = []
total = 0
for ell in range(2, limit+1):
    if prime[ell]:
        total += 1
        n = (32*ell)**4 + 1
        if pow(3,2**20,n) == 1:
            hits.append((ell,n))
print("prime_limit",limit,"tested",total,"fixed_exponent_hits",hits)
assert total == 195993 and hits == []

for s,ell,p,a in [(7,5701,4104721,42108151086480105702266),
                   (8,38431,52266161,2887704696893016550027648476)]:
    n = (2**s*ell)**4 + 1
    for q in [ell,p]:
        assert q > 1 and all(q % d for d in range(2,isqrt(q)+1))
    assert ell**3 > 2**(4*s)
    assert n % p == 0 and n > p and p % ell == 1 and p % 32 == 17
    assert a % n != 1 and pow(a,ell,n) == 1
    full,fixed = pow(a,n-1,n),pow(a,2**(4*s),n)
    assert full == 1 and fixed != 1
    print("higher_counterexample",s,ell,p,n,a,full,fixed)
