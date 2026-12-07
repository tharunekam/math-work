"""Exact original-coordinate residual census, vectorizing simultaneous six-seed closures."""
from itertools import combinations
from pathlib import Path
import json
import numpy as np

def sample(a,b):
    blocks=sorted({tuple(sorted((x+t)%32 for x in v)) for v in (a,b,(0,8,16,24)) for t in range(32)})
    return np.array([sum(1<<x for x in v) for v in blocks],dtype=np.uint32)

record=json.loads(Path(__file__).with_name('regular-cyclic-32-certificates.json').read_bytes())
# Every arbitrary seed of size at most six extends to six, then translates to one containing 0.
masks=np.array([sum(1<<x for x in (0,*t)) for t in combinations(range(1,32),5)],dtype=np.uint32)
assert len(masks)==169911
for row in record['classes']:
    if row['six_seed_max_blocks']>=18:continue
    blocks=sample(*row['full_bases'])
    # Every round is synchronous; a new point can only be used in the next round.
    state=masks.copy(); passes=0
    while True:
        gain=np.zeros_like(state)
        outside=~state
        for b in blocks:
            m=outside & b
            gain |= np.where((m & (m-np.uint32(1)))==0, m, np.uint32(0))
        if not gain.any():break
        state|=gain;passes+=1
    score=np.zeros(len(state),dtype=np.uint8)
    for b in blocks:score+=((state & b)==b)
    maximum=int(score.max())
    assert maximum==row['six_seed_max_blocks']
    print('class',row['id'],'max',maximum,'attained',int((score==maximum).sum()),'synchronous rounds',passes, flush=True)
