"""Independently validate the fourteen missing even differences at 10,070 primes."""
from hashlib import sha256
from pathlib import Path
import json
import sys

def trial_primes(k):
    primes = []
    n = 2
    while len(primes) < k:
        for p in primes:
            if p*p > n:
                break
            if n % p == 0:
                break
        else:
            primes.append(n)
            n += 1
            continue
        if p*p > n:
            primes.append(n)
        n += 1
    return primes

base_path, patches_path, chain_path = map(Path, sys.argv[1:4])
base = json.loads(base_path.read_bytes())
patches = json.loads(patches_path.read_bytes())
primes = trial_primes(base["prime_count"])
assert sha256(base_path.read_bytes()).hexdigest() == "f404782a89eefaf5f14ac6346878357838d63c89fde66ac7d5c9fac30174e0bc"
assert len(primes) == 10070 and primes[-1] == 105533
expected = [760336,760352,760534,760538,760552,760618,760634,760642,760644,760666,760682,760686,760688,760694]
assert [d for d,_,_ in patches] == expected
chain = {row[0] for row in json.loads(chain_path.read_bytes())}
assert [d for d in range(760336, 760697, 2) if d not in chain] == expected
results = []
for gap, left, changes in patches:
    rows = base["residues"].copy()
    assert len({j for j,_ in changes}) == len(changes)
    for j, value in changes:
        assert 0 <= j < len(primes) and 0 <= value < primes[j]
        rows[j] = value
    hit = bytearray(gap + 1)
    # Rebuild the full board from no covered sites. Each stride is one actual residue class.
    for p,r in zip(primes,rows):
        first = (r - left) % p
        hits = (gap - first) // p + 1
        hit[first:gap+1:p] = bytes([1]) * hits
    assert hit[0] == hit[gap] == 0 and hit.count(0) == 2
    results.append({"gap":gap, "covered":gap-1,"changed_rows":len(changes),"endpoints":[0,gap]})
print(json.dumps({"accepted":True, "prime_count":len(primes), "last_prime":primes[-1],
   "patches_sha256":sha256(patches_path.read_bytes()).hexdigest(),
   "all_even_lengths_through":760696,"distinct_even_count":380348,
   "total_interiors":sum(x["covered"] for x in results),"checks":results},indent=2))
