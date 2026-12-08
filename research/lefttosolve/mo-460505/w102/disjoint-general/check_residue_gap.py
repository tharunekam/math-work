#!/usr/bin/env python3
"""Exact direct-loop census of nonprojective residue excesses u<=100.
No construction is claimed; these are arithmetic necessary conditions only.
"""
from collections import Counter
from hashlib import sha256
import json

MAX_U = 100
rows = []
rejected = Counter()
tested = 0
for s in range(5, MAX_U * (MAX_U - 1) + 1):
    for u in range(2, MAX_U + 1):
        t = s + u
        r = 1 + (s - 1) * t
        if r * t % s:
            continue
        p = r * t // s
        for k in range(3, s - 1):
            tested += 1
            m = 1 + (k - 1) * s
            v = 1 + (k - 1) * r
            if m * s % k or v * r % k or v * p % m:
                rejected['integrality'] += 1
                continue
            b = m * s // k
            E = p - b - m * u
            if E <= 0:
                rejected['nonpositive_E'] += 1
                continue
            # Independently check the proved unrestricted E lower bound,
            # then the congruence-sensitive first and second moments.
            R = r - m
            h = k - 1
            a = (t - m) % h
            assert R > 0
            eligible = E >= min(s + 1, 2 * k - 1)
            eligible &= E >= 1 + s * ((a or h) - 1)
            eligible &= E * s >= a * R
            j = a + h * ((E * s - a * R) // (h * R))
            eligible &= E * (E - 1) >= (2 * j + h - 1) * E * s - j * (j + h) * R
            rows.append((u, k, s, t, m, v, E, int(eligible)))
rows.sort()
mins = {}
strong_mins = {}
for row in rows:
    u, k, *_ = row
    mins.setdefault(k, row)
    if row[-1]:
        strong_mins.setdefault(k, row)
serialized = '\n'.join(','.join(map(str, r)) for r in rows) + '\n'
print(json.dumps(dict(max_u=MAX_U, tested=tested, rejected=dict(rejected),
                      positive=len(rows), stronger=sum(r[-1] for r in rows),
                      minima=mins, stronger_minima=strong_mins,
                      digest=sha256(serialized.encode()).hexdigest()),sort_keys=True))
assert set(mins) == set(range(3, 9))
assert {k:r[0] for k,r in mins.items()} == {3:5,4:17,5:24,6:37,7:71,8:97}
# Independent finite check of the analytic lower bound on the whole census.
assert all(u >= k*(k-3)+2 for u,k,*_ in rows)
