"""Verify the finite covering and all weight certificates in Exact31.lean."""
from itertools import product
from pathlib import Path
import re

source = Path(__file__).with_name("Exact31.lean").read_text()
primes = [p for p in range(2, 32) if all(p % d for d in range(2, p))]
assert primes == [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
witness_text = source.split("private def witnessResidue", 1)[1].split("private theorem cover57", 1)[0]
witness = {int(p): int(r) for p,r in re.findall(r"\| (\d+) => (\d+)", witness_text)}
assert all(any(m % p == witness[p] for p in primes) for m in range(1, 58))

table = re.findall(r"\| (\d+), (\d+), (\d+) => \{([\d, ]+)\}", source)
sizes = {}
for a,b,c,data in table:
    profile = tuple(map(int, (a,b,c)))
    assert profile not in sizes
    indices = [int(i) for i in data.split(", ")]
    assert len(indices) == len(set(indices))
    sample = [(i-1) % 58 + 1 for i in indices]
    assert all(all(n % p != r for p,r in zip(primes,profile)) for n in sample)
    caps = [max(sum(n % p == r for n in sample) for r in range(p)) for p in primes[3:]]
    assert sum(caps) < len(sample), (profile, caps, sample)
    sizes[profile] = len(sample)
assert set(sizes) == set(product(range(2),range(3),range(5)))
lower_bounds = {}
for line in Path(__file__).with_name("check_minimum.log").read_text().splitlines():
    if not line[:1].isdigit():
        continue
    a, b, c, lower, nodes = map(int, line.split())
    assert (a, b, c) not in lower_bounds and nodes > 0
    lower_bounds[a, b, c] = lower
assert sizes == lower_bounds, "Lean weights differ from the per-profile exhaustive lower bounds."
print("Witness covers all 57 sites. All 30 profiles exclude a cover of 58.")
