"""Rebuild the selected maximal q=73 gap from Hagedorn's classes and check every offset."""
from math import gcd, isqrt, prod
from pathlib import Path
import json

record = json.loads(Path(__file__).with_name("maximal-collision.json").read_bytes())
q = record["q"]
classes = record["oddPrimesAndResidues"]
primes = [2] + [p for p, r in classes]
assert primes == [p for p in range(2,q) if all(p%d for d in range(2,isqrt(p)+1))]
assert all(q%d for d in range(2,isqrt(q)+1))
a, P = 1, 2
for p,r in classes:
    a += P * ((-2*r-a) * pow(P,-1,p) % p)
    P *= p
assert P == prod(primes) == int(record["P"])
a += P * ((-2*record["prime73Residue"]-a)*pow(P,-1,q) % q)
assert a == int(record["start"]) and P*q == int(record["newP"])
old = [i for i in range(191) if gcd(a+i,P)==1]
new = [i for i in range(191) if gcd(a+i,P*q)==1]
assert old == record["oldOffsets"] == [0,10,156,190]
assert new == record["newOffsets"] == [0,190]
assert (a+10)%q == (a+156)%q == 0
print(f"P={P} q={q} start={a} old offsets={old} new offsets={new}")
