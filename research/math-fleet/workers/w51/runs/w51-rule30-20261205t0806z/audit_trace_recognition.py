"""Check the signed first-arrival classification against physical Rule 30 rows."""
from hashlib import sha256
import json
from pathlib import Path


limit = 192
rows = []
state = {0}
for time in range(3*limit+1):
    rows.append(state)
    state = {i for i in range(-time-1, time+2)
             if ((i-1 in state) != ((i in state) or (i+1 in state)))}

comparisons = 0
for site in range(-limit, limit+1):
    distance = abs(site)
    if site < 0:
        expected = 3 if distance % 2 else (8 if distance % 4 else 18)
        deadline = 18
    elif site > 0:
        expected = next(j for j in range(1, 2*distance+1) if site-j in rows[distance])
        deadline = 2*distance
    else:
        expected = None
        deadline = 0
    record = [(site in rows[distance+r]) == (0 in rows[r]) for r in range(deadline+1)]
    comparisons += len(record)
    mismatch = next((r for r, same in enumerate(record) if not same), None)
    assert mismatch == expected, (site, expected, mismatch)
    assert all(record) == (site == 0)

source = Path(__file__).resolve().parent.parent / 'w51-rule30-20261205t0202z' / 'lean' / 'Rule30TraceRecognition.lean'
print(json.dumps({'source_sha256': sha256(source.read_bytes()).hexdigest(),
                  'signed_sites': 2*limit+1, 'min_site': -limit, 'max_site': limit,
                  'cell_comparisons': comparisons, 'kernel_checked': False}, indent=2))
