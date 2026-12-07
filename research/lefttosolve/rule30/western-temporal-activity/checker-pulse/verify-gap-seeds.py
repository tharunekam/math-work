"""Replay full-line Rule 30 by finite sets of black sites, with white exterior."""
from pathlib import Path
import json

examples = json.loads(Path(__file__).with_name('gap-sharp-seeds.json').read_text())
for r in examples:
    seed = set(r['black_initial_sites'])
    b, y = [], []
    for _ in range(r['width']):
        b.append(int(0 in seed))
        y.append(int(2 in seed))
        sites = {p+d for p in seed for d in [-1,0,1]}
        seed = {i for i in sites if (i-1 in seed) != (i in seed or i+1 in seed)}
    times = [i for i,t in enumerate(b) if t]
    e = sum(t-s < r['gap'] for s,t in zip(times, times[1:]))
    assert ''.join(map(str,b)) == r['center'] and ''.join(map(str,y)) == r['east2']
    assert (sum(b),sum(y),e) == (r['population_center'],r['population_east2'],0)
    print(r['width'],r['gap'],sum(b),sum(y),e)
