"""Validate the finite witnesses by trial division and compare every OEIS count."""
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

review = Path(__file__).resolve().parent
work = review.parent

def prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, isqrt(n) + 1))

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

rows = json.loads((work / "witnesses.json").read_text())
facts = json.loads((work / "offset-facts.json").read_text())
assert [r["n"] for r in rows] == list(range(4, 3001))
primes = []
p = 1
while len(primes) < 3000:
    p += 1
    if prime(p):
        primes.append(p)
offsets = {k for k in range(1, 3000) if prime(pow(k, -1, primes[k-1]))}
for r in [*rows, *facts]:
    k, pk, q = r["k"], r["nth_prime"], r["inverse"]
    assert 1 <= k < 3000 and pk == primes[k-1]
    assert prime(q) and q < pk and q == pow(k, -1, pk) and k*q % pk == 1
    if "n" in r:
        n, p = r["n"], r["p"]
        assert prime(p) and p < n and p+k == n
assert {r["k"] for r in rows} == {r["k"] for r in facts}
bfile = review / "A242802-b.txt"
data = {int(n):int(value) for line in bfile.read_text().splitlines()
        if line.strip() and not line.startswith("#") for n,value in [line.split()]}
shortPrimes = [p for p in primes if p < 3000]
for n in range(1,3001):
    count = sum(n-p in offsets for p in shortPrimes if p < n)
    assert count == data[n], (n,count,data[n])
    assert (count > 0) == (n >= 4)
result = {"result":"pass","scope":"Witness certificate and OEIS count cross-check only",
          "integer_interval":[4,3000],"total_witnesses":len(rows),
          "distinct_offsets":len(facts),"largest_used_offset":max(r["k"] for r in facts),
          "oeis_count_comparisons":3000, "source":"https://oeis.org/A242802/b242802.txt",
          "files_sha256":{p.name:digest(p) for p in [work/"offset-facts.json",work/"witnesses.json",bfile]}}
(review/"witness-audit.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result))
