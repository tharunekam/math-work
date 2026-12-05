"""Use the three certified four-transversal quotients as the lifting input."""
from itertools import combinations
from pathlib import Path
import json
cases=[json.loads(l)['columns'] for l in Path('../cyclic11/quotient4.jsonl').read_text().splitlines()]
rows=sorted({min(tuple(sorted((a*x+b)%11 for x in t)) for a in range(1,11) for b in range(11))
             for t in combinations(range(11),4)})
print(len(cases),len(rows))
for c in cases:
    for col in c:print(*col)
for t in rows:print(*t)
