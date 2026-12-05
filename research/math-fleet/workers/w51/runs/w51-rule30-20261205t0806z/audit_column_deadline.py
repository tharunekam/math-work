"""Replay the global first-difference formula on physical singleton rows."""
from hashlib import sha256
import json
from pathlib import Path


def mirror_age(m):
    for divisor, age in ((2,1), (4,3), (8,4), (16,6),
                         (32,7), (64,9), (128,15), (256,16)):
        if m % divisor:
            return age
    return 18


pairs = {(p,q) for p in range(-48,49) for q in range(p+1,49)}
pairs.update((-m,m) for m in range(1,513))
latest = 512+18
rows = []
state = {0}
for t in range(latest+1):
    rows.append(state)
    state = {x for x in range(-t-1,t+2)
             if ((x-1 in state) != ((x in state) or (x+1 in state)))}

comparisons = 0
for p, q in pairs:
    first = abs(p)+mirror_age(abs(p)) if abs(p) == abs(q) else min(abs(p),abs(q))
    for t in range(first+1):
        assert ((p in rows[t]) == (q in rows[t])) == (t < first), (p,q,t)
        comparisons += 1
    if abs(p) != abs(q):
        black, white = (p,q) if abs(p) < abs(q) else (q,p)
    else:
        east_black = abs(p) % 8 == 0 and abs(p) % 32 != 0
        black, white = (q,p) if east_black else (p,q)
    assert black in rows[first] and white not in rows[first], (p,q,first)

source = Path(__file__).resolve().parent.parent / 'w51-rule30-20261205t0202z' / 'lean' / 'Rule30ColumnDeadline.lean'
print(json.dumps({'source_sha256': sha256(source.read_bytes()).hexdigest(),
                  'distinct_site_pairs': len(pairs), 'cell_comparisons': comparisons,
                  'signed_interval': [-48,48], 'additional_mirror_radii_through': 512,
                  'first_color_pairs_checked': len(pairs), 'last_global_time': latest, 'lean_kernel_checked': False}, indent=2))
