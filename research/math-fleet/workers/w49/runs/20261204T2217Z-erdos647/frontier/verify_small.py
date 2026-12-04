"""Replay the stage bounds and the 94 explicit rows of SmallExclusion.lean."""

from collections import Counter
from pathlib import Path
import argparse
import re


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('source', nargs='?', type=Path,
                    default=Path(__file__).resolve().parent.parent / "SmallExclusion.lean")
source = parser.parse_args().source.read_text()
rule_form = re.compile(r"\(W:=(\d+)\) \(P:=(\d+)\) \(j:=(\d+)\) \(k:=(\d+)\) \(d:=(\d+)\)")
row_form = re.compile(r"exact reject_row \(m := (\d+)\) \[([\d,]+)\] pass")
stages = [(1, 24, 68), (24, 68, 228), (120, 228, 330), (360, 330, 1770), (2520, 1770, 97368)]
cuts = {1: 68, 2: 68, 4: 68, 12: 68, 24: 228, 120: 330, 360: 1770}
primes = {1: 2, 2: 2, 4: 3, 12: 2, 24: 5, 120: 3, 360: 7}

rules = set()
for entries in rule_form.findall(source):
    wheel, prime, residue, shift, divisor = map(int, entries)
    assert primes[wheel] == prime and 0 < residue < prime
    assert divisor**2 + shift <= cuts[wheel] and 0 < shift <= wheel * residue
    assert (wheel * prime) % divisor == (wheel * residue - shift) % divisor == 0
    count = sum(divisor % d == 0 for d in range(1, divisor + 1))
    assert shift + 2 < 2 * count
    assert (wheel, residue) not in rules
    rules.add((wheel, residue))
assert rules == {(w, r) for w, p in primes.items() for r in range(1, p)}

endpoints = [w * t for w, lo, hi in stages for t in range(lo // w + 1, hi // w + 1)]
rows = row_form.findall(source)
assert len(rows) == len(endpoints) == 94
for n, (witness, values) in zip(endpoints, rows, strict=True):
    m = int(witness)
    ds = [int(value) for value in values.split(",")]
    assert 0 < m < n and m + len(ds) > n + 2 and len(ds) == len(set(ds))
    assert all(d > 0 and m % d == 0 for d in ds)

tau = [0] * 97369
for d in range(1, len(tau)):
    for m in range(d, len(tau), d):
        tau[m] += 1
first_failures = Counter(next(k for k in range(1, 7) if tau[n - k] > k + 2) for n in range(25, 97369))
print(f"{len(rules)} wheel residue rules; {len(rows)} explicit exceptions verified")
print(f"{sum(first_failures.values())} direct checks; first-failure counts {dict(sorted(first_failures.items()))}")
