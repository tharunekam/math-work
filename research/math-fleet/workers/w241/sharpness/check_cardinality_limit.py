"""Enumerate parity-even six- and seven-sets for the two explicit Lean colorings."""
from itertools import combinations
from pathlib import Path
import json
import math
import re

source = Path(__file__).with_name("EndpointWitness.lean").read_text()
points = tuple(range(16))
records = {}
for name in ("colorBits", "fourBits"):
    bits = int(re.search(r"def " + name + r" : Nat := (\d+)", source)[1])
    colors = {triple: (bits >> i) & 1 for i, triple in enumerate(combinations(points, 3))}
    odd = {q for q in combinations(points, 4)
           if sum(colors[t] for t in combinations(q, 3)) % 2}
    counts = {size: sum(all(q not in odd for q in combinations(s, 4))
                        for s in combinations(points, size)) for size in (6, 7)}
    records[name] = {"total": {n: math.comb(16, n) for n in (6, 7)}, "even": counts}
assert records["colorBits"]["even"] == {6: 11, 7: 0}
assert records["fourBits"]["even"] == {6: 14, 7: 0}
print(json.dumps(records, indent=2))
