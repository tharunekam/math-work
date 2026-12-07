"""Recompute the divisors giving original cubic residue obstructions at 289..320."""
import json
from pathlib import Path
from math import isqrt

data=json.loads((Path(__file__).parent/'prime-window.json').read_text())
for j in range(289,321):
    primes=[p for p in range(2,j+1) if j%p==0 and
            all(p%q for q in range(2,isqrt(p)+1)) and
            all((z**3-z-210768)%p for z in range(p))]
    assert primes==data['matrix'][str(j)]
remaining=[int(j) for j,ps in data['matrix'].items() if not ps]
assert remaining==data['remaining'] and min(remaining)==data['firstUnexcluded']
print('24 of 32 magnitudes excluded, including both signs of 289 and 290.')
print('First remaining absolute signed midpoint: 291.')
