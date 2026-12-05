"""Rebuild the q=71 ordered-primorial witness and check the entire 151-integer window."""
from math import gcd, isqrt, prod
from pathlib import Path
import json

record = json.loads(Path(__file__).with_name("ordered-collision.json").read_bytes())
q = record["q"]
primes = record["primes"]
residues = record["residues"]
assert [2] + primes == [p for p in range(2, q)
                         if all(p % d for d in range(2, isqrt(p) + 1))]
assert all(q % d for d in range(2, isqrt(q) + 1))
assert len(primes) == len(residues)
assert all(0 < r < p and r != q % p for p, r in zip(primes, residues))
assert all(any(t % p == r for p, r in zip(primes, residues)) for t in range(1, q))
a, P = 1, 2
for p, r in zip(primes, residues):
    a += P * ((-2*r - a) * pow(P, -1, p) % p)
    P *= p
assert P == prod([2] + primes) == int(record["P"])
assert a == int(record["unshiftedOldStart"])
a += P * (-a * pow(P, -1, q) % q)
b = a + 2*q
low, high, newP = int(record["low"]), int(record["high"]), P*q
assert (a, b, newP) == (int(record["a"]), int(record["b"]), int(record["newP"]))
old = [x for x in range(low, high + 1) if gcd(x, P) == 1]
new = [x for x in range(low, high + 1) if gcd(x, newP) == 1]
assert old == [low, a, b, high] == list(map(int, record["oldUnits"]))
assert new == [low, high] == list(map(int, record["newUnits"]))
assert [x-y for x, y in zip(old[1:], old)] == record["oldGapSizes"] == [6,142,2]
assert high-low == record["newGap"] == 150
assert a%q == b%q == 0
print(f"P={P} q={q} start={low} old offsets={[x-low for x in old]} new offsets={[x-low for x in new]}")
