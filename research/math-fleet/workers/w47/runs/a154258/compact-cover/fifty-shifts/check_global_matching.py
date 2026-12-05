"""Verify the fifty-shift certificates with one hundred different indices."""
import json
from math import prod
from pathlib import Path

fib = [0,1]
for j in range(165):
    fib.append(fib[-1]+fib[-2])
primes = [q for q in range(2,51) if all(q%d for d in range(2,q))]
data = json.loads(Path(__file__).with_name("sharp-global-matching.json").read_text())
for E in data:
    e = E["parity"]
    rows = [(r["s"],r["t"],int(r["x"])) for r in E["rows"]]
    assert len(rows) == len({x for s,t,x in rows}) == 50
    indices = [i for s,t,x in rows for i in (s,t)]
    assert min(indices)>=2 and len(set(indices))==100
    for s,t,x in rows:
        assert x == fib[s]+fib[t]**2 and (x+1)%2==e and (fib[s]%2 or fib[t]%2)
    J = E["highest_index"]
    H = int(E["height"])
    assert J == 150+e == max(indices) and H == fib[J]+1 == max(x for s,t,x in rows)
    assert sum(fib[i]%2==e for i in range(2,J)) == (99 if e else 49)
    assert int(E["primorial"]) == prod(primes)
    A = int(E["common_residue"])
    assert E["missing_residues"] == [[p,A%p] for p in primes]
    assert all((A-x)%p for s,t,x in rows for p in primes)
    print("100 different Fibonacci indices; input parity",e,"optimal height",H)
