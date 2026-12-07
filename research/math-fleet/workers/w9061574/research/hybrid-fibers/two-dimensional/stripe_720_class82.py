"""Extend stripe-720-partial.json with the k=82 family and verify all CRT conditions."""
from pathlib import Path
import json
from math import gcd
from runpy import run_path

base = run_path(str(Path(__file__).with_name("stripe_720_partial.py")))
rows = json.loads(Path(__file__).with_name("stripe-720-class82.json").read_text())
x, M = base["x"], base["M"]
for p,e,a,b,c,g in rows:
    assert gcd(M, p) == 1
    assert pow(g, a, p) == 2 and pow(g, b, p) == 3 and pow(g, e, p) == 1
    assert (a*720*36) % e == (b*720*36) % e == 0
    t = -pow(g, -c, p) % p
    x += M * ((t-x) * pow(M, -1, p) % p)
    M *= p
for u in range(36):
    for v in range(36):
        assert any((a*(82+720*u)+b*720*v) % e == c for p,e,a,b,c,g in rows)
assert x > max([r[0] for r in rows] + base["primes"])
print("717/720 entire horizontal families, all 1296 extra cells OK; remaining 226 514 658")
print("initial CRT representative", x)
print("progression modulus", M)
