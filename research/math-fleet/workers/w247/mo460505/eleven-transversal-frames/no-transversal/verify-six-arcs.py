"""Verify the sixteen orbit matrices and the Bose positive control."""
from collections import Counter
from itertools import combinations, permutations
import json
from pathlib import Path
base=Path(__file__).resolve().parent
cases=json.loads((base/'six-arc-matrices.json').read_bytes())
def normal(M):
    cols=list(zip(*M))
    return min(tuple(sorted(tuple(c[i] for i in g) for c in cols)) for g in permutations(range(6)))
seen=set()
for source in cases:
    M=[[int(v) for v in row] for row in source.split('/')]
    assert len(M)==6 and all(sorted(r)==[0]*5+[1]*3+[2]*5 for r in M)
    assert all(sum(r[j] for r in M)==6 and any(r[j]!=1 for r in M) for j in range(13))
    assert all(sum(u*v for u,v in zip(a,b))==11 for a,b in combinations(M,2))
    seen.add(normal(M))
assert len(seen)==len(cases)==16
rows=[json.loads(s) for s in (base/'six-arc-receipt.jsonl').read_text().splitlines()]
assert sorted(r['index'] for r in rows)==list(range(16))
assert all('blocks' not in r and r['layers'][-1]==0 and sum(r['rows'])==r['nodes'] for r in rows)
assert sum(r['nodes'] for r in rows)==51591162
assert [sum(r['layers'][i] for r in rows) for i in range(7)]==[0,384,12672,358497,2830,0,0]
control=json.loads((base/'bose-33-receipt.json').read_bytes())
def move(x,t):return 11*(x//11)+(x+t)%11
blocks=[tuple(sorted(move(x,t) for x in b)) for b in control['blocks'] for t in range(11)]
assert len(blocks)==len(set(blocks))==176 and all(len(set(b))==3 for b in blocks)
pairs=Counter(p for b in blocks for p in combinations(b,2))
assert len(pairs)==528 and set(pairs.values())=={1}
print('Sixteen inequivalent matrices, 51,591,162 visits, zero designs; Bose positive on 33 points, 176 blocks, 528 pairs.')
