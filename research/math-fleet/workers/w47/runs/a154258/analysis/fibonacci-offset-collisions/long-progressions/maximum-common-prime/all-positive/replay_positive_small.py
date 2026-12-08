"""Independently reconstruct the positive Fibonacci rectangle and audit its exact bands and its modular rejection certificate."""
from ast import literal_eval
from bisect import bisect_right
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys

source = Path(sys.argv[1])
raw = source.read_bytes()
text = raw.decode()
mask_text, band_text = text.split("private def slots", maxsplit=1)
mask = {int(i): int(word, 16) for i, word in re.findall(
    r"^  \| (\d+) => 0x([0-9a-f]+)$", mask_text, re.MULTILINE)}
slots = {int(i): literal_eval(values) for i, values in re.findall(
    r"^  \| (\d+) => (\[.+\])$", band_text, re.MULTILINE)}
bound = 30_000_000
fibs = [0, 1]
while len(fibs) <= 90:
    fibs.append(fibs[-1] + fibs[-2])
fib_shifts = {fibs[s] + fibs[t] ** 2 for s in range(2, 91) for t in range(2, 46)}
modulus = 50849
expected = [0] * ((modulus + 2047) // 2048)
for x in fib_shifts:
    residue = x % modulus
    expected[residue // 2048] |= 1 << (residue % 2048)
assert mask == dict(enumerate(expected))

def possible(n):
    residue = n % modulus
    return bool((mask[residue // 2048] >> (residue % 2048)) & 1)

assert all(q % 257 == i and all(x // bound == q for x in values)
           for i, pairs in slots.items() for q, values in pairs)
all_bands = [x for pairs in slots.values() for _, values in pairs for x in values]
assert len(all_bands) == len(fib_shifts) and set(all_bands) == fib_shifts
sorted_shifts = sorted(fib_shifts)
first_missing = Counter()
modular_missing = Counter()
for i, x in enumerate(sorted_shifts):
    end = bisect_right(sorted_shifts, x + bound)
    for y in sorted_shifts[i + 1:end]:
        step = y - x
        for row in range(2, 7):
            if not possible(x + row * step):
                modular_missing[row] += 1
                break
        else:
            raise AssertionError(f"modular ambiguity at {x=} {step=}")
        for row in range(2, 7):
            if x + row * step not in fib_shifts:
                first_missing[row] += 1
                break
        else:
            raise AssertionError(f"seven terms at {x=} {step=}")
print(json.dumps({"rectangle": {"s":[2,90], "t":[2,45]}, "step_range":[1,bound],
                  "source_sha256":hashlib.sha256(raw).hexdigest(),
                  "index_pairs":89*44, "distinct_shifts":len(fib_shifts), "candidate_pairs":sum(first_missing.values()),
                  "modulus":modulus,"occupied_residues":sum(w.bit_count() for w in expected),
                  "first_missing_term_index":dict(sorted(first_missing.items())),
                  "first_missing_modular_term_index":dict(sorted(modular_missing.items())), "seven_term_count":0},indent=2))
