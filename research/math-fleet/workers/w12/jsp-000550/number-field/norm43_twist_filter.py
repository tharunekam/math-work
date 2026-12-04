"""Walk every S-squareclass vector against all supplied local images."""
import ast
import json
from pathlib import Path

base = Path(__file__).resolve().parent
rows = [ast.literal_eval(line.removeprefix("PLACE "))
        for line in (base / 'norm43_places.txt').read_text().splitlines()
        if line.startswith("PLACE ")]
assert {2, 3, 5, 7, 181} <= {p for p, _, _ in rows}
survivors = list(range(1 << 18))
history = []
for p, columns, allowed in rows:
    assert len(columns) == 18
    image = [0]
    for column in columns:
        image.extend(i ^ column for i in image[:])
    legal = set(allowed)
    survivors = [v for v in survivors if image[v] in legal]
    history.append([p, len(legal), len(survivors)])
assert 0 in survivors
out = dict(twists=1 << 18, primes=len(rows), counts=history, survivors=survivors)
(base / 'norm43_twist_filter.json').write_text(json.dumps(out, indent=2) + '\n')
print(len(survivors), history[:10], survivors[:100])
