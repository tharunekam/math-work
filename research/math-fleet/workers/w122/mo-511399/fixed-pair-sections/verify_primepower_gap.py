"""Verify the prime-power difference certificate using only built-in integer arithmetic."""
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
import sys

data = json.loads(Path(sys.argv[1]).read_text())
limit = int(data["limit"])
entries = data["entries"]


def square(n):
    return n >= 0 and isqrt(n)**2 == n


@lru_cache(None)
def verify_prime(p):
    if p == 2:
        return
    assert p >= 3
    rows = data["primality"][str(p)]
    factors = [int(q) for q, _, _ in rows]
    assert len(set(factors)) == len(factors)
    assert all(2 <= q < p for q in factors)
    assert prod(int(q)**e for q,e,a in rows) == p-1
    for q,e,a in rows:
        q = int(q)
        assert e > 0
        verify_prime(q)
        assert pow(a,p-1,p) == 1
        assert gcd(pow(a,(p-1)//q,p)-1,p) == 1


seen = set()
solutions = set()
pell_candidates = exponent_tests = 0
u, v = 1, 1
while (u-1)//2 <= limit:
    assert u*u - 2*v*v == -1
    for r in ((u-1)//2, (u+1)//2):
        if not 1 <= r <= limit:
            continue
        pell_candidates += 1
        if r % 12:
            continue
        assert str(r) not in seen
        seen.add(str(r))
        left, right = 2*r*r-2*r+1, 2*r*r+2*r+1
        assert gcd(left,right) == 1 and square(left) != square(right)
        other = right if square(left) else left
        witness = entries[str(r)]
        if "split" in witness:
            d = int(witness["split"])
            assert 1 < d < other and other % d == 0
            assert gcd(d,other//d) == 1
            assert not square(d) and not square(other//d)
            continue
        p = int(witness["prime"])
        verify_prime(p)
        assert other % p == 0 and square(other//p)
        w = 2*r
        upper = (w*w//2 - 1)**2 + 1
        k = p
        while k <= upper:
            exponent_tests += 1
            rhs = k*k + k*w*w - 1
            if square(rhs):
                solutions.add((isqrt(rhs)-k,isqrt(rhs)+k))
            k *= p*p
    u, v = 3*u+4*v, 2*u+3*v

assert seen == set(entries)
assert not solutions
half_gap = int(sys.argv[2])
assert half_gap**7 <= 4*limit**2
print(f"{pell_candidates} Pell parameters, {len(seen)} surviving the modulus check, "
      f"{exponent_tests} exact prime-power tests, no symmetric pair, "
      f"all prime-power half-gaps through {half_gap}")
