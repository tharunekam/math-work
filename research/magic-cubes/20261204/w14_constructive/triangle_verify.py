"""Reconstruct multiplicative Fermat triangles and every shared-pivot grid."""
from itertools import combinations
from collections import defaultdict,Counter
from functools import lru_cache
import sys,json
from moving_edges import *
from weighted_completion_verify import verify
H,L=map(int,sys.argv[1:]);pref=HERE/f'triangle_{H}_{L}'
@lru_cache(None)
def ratio(b,ns):
    R=linear(native_basis(b),ns);return (R[1]+36*b)/(R[1]-36*b)
seen=defaultdict(set);cnt=Counter()
for row in pref.with_suffix('.survivors').open():
    ns=list(map(int,row.split()));r=ratio(39331,tuple(ns[:4]));s=ratio(980317,tuple(ns[4:]));cnt['sieved']+=1
    if r*s==0 or r==s:continue
    u=rc((r**3-1)/39331);v=rc((s**3-1)/980317);w=rc(((s/r)**3-1)/191611)
    assert u is not None and v is not None
    if w is None:continue
    cnt['rational triangles']+=1
    inv=(s**3-r**3)/(s**3-1)
    if r<0 or s<0:continue
    xyz=tuple(z/abs(u) for z in (1,r,s));seen[inv].add(xyz);cnt['positive triangles']+=1
    print('positive coordinates',ns,'ratios',r,s,'normalized column',*xyz)
for P,cols in seen.items():
    for trip in combinations(cols,3):
        if len({col[1]**3-col[0]**3 for col in trip})!=1:continue
        rr=[[col[i] for col in trip] for i in range(3)]
        if len(set(sum(rr,[])))==9:
            raw={'kind':'additive_roots','roots':[[str(y) for y in r] for r in rr]}
            out=verify(raw);print('FULL VERIFIED WITNESS',out,flush=True)
            (HERE/'verified_witness.json').write_text(json.dumps(raw)+'\n')
print('counts',dict(cnt),'column counts per pivot',sorted(map(len,seen.values())))
