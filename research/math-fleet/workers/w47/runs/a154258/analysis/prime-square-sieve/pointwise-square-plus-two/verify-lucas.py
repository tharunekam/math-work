"""Replay every certificate and verify each original claim with Python's standard library."""
import gzip
import json
import math
from pathlib import Path

root = Path(__file__).resolve().parent
alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n)+1))

known = {p for p in range(2,98) if trial_prime(p)}
nodes = 0
with gzip.open(root / "lucas-certificates.txt.gz", "rt", encoding="ascii") as source:
    for line in source:
        p, g, *factors = map(int, line.split())
        assert p > 97 and 1 < g < p and p not in known
        assert all(q in known for q in factors) and math.prod(factors) == p-1
        assert pow(g,p-1,p) == 1
        assert all(pow(g,(p-1)//q,p) != 1 for q in set(factors))
        known.add(p)
        nodes += 1

pairs = "".join((root / "index-pairs.txt").read_text().split())
roots = [m for m in range(1732051,2000001) if trial_prime(m)]
assert len(pairs) == 2*len(roots)
fib = [0,1]
while len(fib) < 64:
    fib.append(fib[-1]+fib[-2])
for rank,m in enumerate(roots):
    i,j = (alphabet.index(ch) for ch in pairs[2*rank:2*rank+2])
    assert i > 1 and j > 1 and (fib[i] % 2 or fib[j] % 2)
    p = m*m + 2 - fib[i] - fib[j]*fib[j]
    assert p in known and p % 2 == 1 and p+fib[i]+fib[j]**2 == m*m+2
print(json.dumps({"all_prime_roots": len(roots), "first": roots[0], "last": roots[-1],
                  "verified_lucas_nodes": nodes, "first_input": roots[0]**2+2,
                  "last_input": roots[-1]**2+2},sort_keys=True))
