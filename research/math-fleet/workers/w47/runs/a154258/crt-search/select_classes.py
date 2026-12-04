"""Select low-coverage even CRT classes for an exact candidate search."""
import json
from math import prod
from random import Random

import numpy as np

primes = [3,5,7,11,13,17,19,23,29,31]
limit = 10**16
modulus = 2*prod(primes)
fibs = [1,2]
while fibs[-1] < limit:
    fibs.append(sum(fibs[-2:]))
shifts = sorted({s+t*t for s in fibs for t in fibs
                 if s+t*t < limit and (s+t*t)%2})
values = np.array(shifts, dtype=np.uint64)
rows = np.array([values % p for p in primes], dtype=np.int16)
rng = Random(1258258)
classes = {}
for attempt in range(1600):
    x = np.array([rng.randrange(p) for p in primes])
    hit = (rows == x[:, None]).sum(0)
    order = list(range(len(primes)))
    for cycle in range(10):
        changed = False
        rng.shuffle(order)
        for i in order:
            hit -= rows[i] == x[i]
            counts = np.bincount(rows[i][hit == 0], minlength=primes[i])
            choices = np.flatnonzero(counts == counts.max())
            new = int(rng.choice(choices))
            changed |= (new != x[i])
            x[i] = new
            hit += rows[i] == x[i]
        if not changed:
            break
    r = sum(int(v)*(modulus//p)*pow(modulus//p, -1, p) for v,p in zip(x,primes)) % modulus
    assert r % 2 == 0
    classes[r] = int((hit == 0).sum())
selected = sorted(classes, key=lambda r: (classes[r],r))[:24]
print(json.dumps(dict(primes=primes, modulus=modulus, ranking_limit=limit,
                      restarts=1600, distinct_classes=len(classes),
                      classes=[dict(r=r, surviving_shifts=classes[r]) for r in selected]),indent=2))
