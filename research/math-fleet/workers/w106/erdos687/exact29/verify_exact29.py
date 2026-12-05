"""Verify the finite covering and all weight certificates in Exact29.lean."""
from itertools import product
from pathlib import Path
import re

source = Path(__file__).with_name("Exact29.lean").read_text()
primes = [p for p in range(2, 30) if all(p % d for d in range(2, p))]
assert primes == [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
witness_text = source.split("private def witnessResidue", 1)[1].split("private theorem cover45", 1)[0]
witness = {int(p): int(r) for p,r in re.findall(r"\| (\d+) => (\d+)", witness_text)}
assert all(any(m % p == witness[p] for p in primes) for m in range(1, 46))

table = re.findall(r"\| (\d+), (\d+), (\d+) => \{([\d, ]+)\}", source)
seen = set()
for a,b,c,data in table:
    profile = tuple(map(int, (a,b,c)))
    assert profile not in seen
    seen.add(profile)
    indices = [int(i) for i in data.split(", ")]
    assert len(indices) == len(set(indices))
    sample = [(i-1) % 46 + 1 for i in indices]
    assert all(all(n % p != r for p,r in zip(primes,profile)) for n in sample)
    caps = [max(sum(n % p == r for n in sample) for r in range(p)) for p in primes[3:]]
    assert sum(caps) < len(sample), (profile, caps, sample)
assert seen == set(product(range(2),range(3),range(5)))
print("Witness covers all 45 sites. All 30 profiles exclude a cover of 46.")
