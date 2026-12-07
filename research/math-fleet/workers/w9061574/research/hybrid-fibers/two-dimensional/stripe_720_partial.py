"""Exact replay of the current partial D=720 stripe. Uses only Python's standard library."""
import json
from pathlib import Path

data = json.loads(Path(__file__).with_name("stripe-720-partial.json").read_text())
base, broad, middle = map(data.__getitem__, ("stationary", "broad", "middle"))
primes = [r[0] for r in base + broad + middle]
assert len(set(primes)) == len(primes)
for p, e, r in base:
    assert pow(2, e, p) == pow(3, 720, p) == 1
    assert 720 % e == 0
holes = [k for k in range(720) if all(k % e != r for p, e, r in base)]
expected = {k for k in range(720) if k % 60 == 3 or k % 180 == 103 or k in data["remaining"]}
assert set(holes) == expected and len(holes) == 20
for rows, offset, step, period in ((broad, 3, 60, 140), (middle, 103, 180, 3)):
    for p, e, a, b, c, g in rows:
        assert pow(g, a, p) == 2 and pow(g, b, p) == 3 and pow(g, e, p) == 1
        assert (a * step * period) % e == (b * 720 * period) % e == 0
    for u in range(period):
        for v in range(period):
            assert any((a * (offset + step * u) + b * 720 * v) % e == c for p,e,a,b,c,g in rows)

# A direct CRT lift verifies consistency and ensures every divisor is proper.
from math import gcd
x, M = 1, 6
for p, residue in [(p, -pow(2, -r, p) % p) for p,e,r in base] + [
    (p, -pow(g, -c, p) % p) for p,e,a,b,c,g in broad + middle]:
    assert gcd(M, p) == 1
    x += M * ((residue-x) * pow(M, -1, p) % p)
    M *= p
assert x > max(primes)
print(f"720 partial stripe: {len(primes)} moduli; 716/720 entire horizontal residue families guaranteed; four pending {data['remaining']}")
print("initial CRT representative", x)
print("progression modulus", M)
