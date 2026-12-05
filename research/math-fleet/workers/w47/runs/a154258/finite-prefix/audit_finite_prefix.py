"""Recompute the interval, the tested shifts and all source witnesses independently."""
import ast
import hashlib
import json
import math
from pathlib import Path
import sys


source = Path(sys.argv[1]).read_text()
rows = ast.literal_eval(source.split("private def table")[1].split(":=", 1)[1]
                        .split("private def", 1)[0].strip())
fib = [0, 1]
while len(fib) <= max(max(i, j) for _, i, j in rows):
    fib.append(sum(fib[-2:]))
for shift, s, t in rows:
    assert s > 1 and t > 1 and (fib[s] % 2 or fib[t] % 2)
    assert fib[s] + fib[t] ** 2 == shift
prime = {n for n in range(3, 10181, 2)
         if all(n % d for d in range(2, math.isqrt(n) + 1))}
new_row_required = []
for n in range(5, 10181):
    hits = [i for i, (shift, _, _) in enumerate(rows) if n-shift in prime]
    assert hits, n
    if hits[0] == len(rows)-1:
        new_row_required.append(n)
assert new_row_required == [10127]
print(json.dumps({"bounds": [5, 10180], "inputs": 10176,
                  "rows": len(rows), "last_row": rows[-1],
                  "last_row_essential_at": new_row_required,
                  "lean_sha256": hashlib.sha256(source.encode()).hexdigest()}, indent=2))
