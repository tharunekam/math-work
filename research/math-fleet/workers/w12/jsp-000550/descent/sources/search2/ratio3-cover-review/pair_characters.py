"""Separate all 128 pair-norm classes by seven residue characters at rational-split root pairs."""
import json
import math
from pathlib import Path

base=Path(__file__).resolve().parent
raw=(base.parent/"ratio3/local.txt").read_text().splitlines()
poly=json.loads(next(s[6:] for s in raw if s.startswith("MODEL ")))[1]
gens=json.loads(next(s[6:] for s in raw if s.startswith("BASIS ")))
witnesses=[[131,103,108],[163,30,84],[173,6,119],[173,6,139],[179,66,124],[197,124,157],[211,99,162]]
rows=[]
for p,r,s in witnesses:
    ev=lambda co,u:sum(c*pow(u,j,p) for j,c in enumerate(co))%p
    assert not any(p%i==0 for i in range(2,math.isqrt(p)+1)) and r!=s
    deriv=[i*c for i,c in enumerate(poly) if i]
    assert all(ev(poly,u)==0 and ev(deriv,u)!=0 for u in (r,s))
    assert (r-1)**2%p!=(s-1)**2%p
    mask=0
    for j,(den,co) in enumerate(gens):
        assert den%p!=0
        prod=ev(co,r)*ev(co,s)%p
        assert prod
        mask|=(pow(prod,p//2,p)!=1)<<j
    rows.append(mask)
characters={sum(((m&row).bit_count()%2)<<i for i,row in enumerate(rows)) for m in range(128)}
assert characters==set(range(128))
print(json.dumps({"prime_and_two_simple_roots":witnesses,"characters":rows,"distinct_images":len(characters)},indent=2))
