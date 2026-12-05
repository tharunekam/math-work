"""Exact CF on models obtained by exhausting origin choices; reuse known complete signature entries."""
from pathlib import Path
from math import isqrt,prod
import gzip,json,sys
p=Path(__file__).resolve().parent
src=p.parent/'signature/prerequisites'
sys.path.insert(0,str(src))
from follow import search
X=10**120
models={}
for l in (p/'single-anchor.jsonl').read_bytes().splitlines():
    row=json.loads(l)
    for z in row['anchored']:models.setdefault(tuple(z['abc']),set()).add(z['t'])
for abc,seed in sorted(models.items()):
    r=search(abc,X,20000)
    if r['status']=='completed':
        hits=[t for t,y in r['marks']]
        assert seed.issubset(hits)
        assert all(isqrt(prod(1+a*t for a in abc))**2==prod(1+a*t for a in abc) for t in hits)
    print(json.dumps(dict(r,seed=sorted(seed),bound=str(X)),separators=(',',':')),flush=True)
