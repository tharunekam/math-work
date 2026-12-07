"""For every signed exclusion check all 121 possible geometric carriers directly.
Each carrier containing d and s is labelled by coordinates in the basis d,s,v.
A long triple already uses one of the 13 projective lines, with hole s.
There are exactly 27 unsigned local partitions containing that required block.
"""
import base64
from collections import Counter
from itertools import combinations
import hashlib
import json
from pathlib import Path
import sys
import zlib

prior,prj,roots,force=map(Path,sys.argv[1:])
N=2187
rejected=json.loads(prj.read_text())
mask=prior.read_bytes()
assert hashlib.sha256(mask).hexdigest()==rejected['input_signed_sha256']
D=dict(tuple(map(int,line.split())) for line in roots.read_text().splitlines())
H=dict(tuple(map(int,line.split())) for line in force.read_text().splitlines())
assert len(H) in (0,13)
sums=[[sum(((x//t+y//t)%3)*t for t in (1,3,9,27)) for y in range(81)] for x in range(81)]
def add(x,y):
    return sums[x%81][y%81]+81*sums[x//81][y//81]
negative=[add(a,a) for a in range(N)]
rep=[min(a,negative[a]) for a in range(N)]
def allowed(a,s):
    k=a*N+s
    return D.get(a,s)==s and not (mask[k>>3]>>(k%8)&1)
loc=[i for i in range(1,27) if rep[i]==i]
def line(a,b):
    return frozenset([a,b,rep[add(a,b)],rep[add(a,negative[b])]])
lines={line(u,v) for u,v in combinations(loc,2)}
allblocks=[(h,l-{h},l) for l in lines for h in l]
anchor=next(b for b in allblocks if b[0]==3 and b[2]==line(1,3))
choices=[]
for p,q in combinations(allblocks,2):
    triple=(anchor,p,q)
    used=set.union(*(set(b[1]) for b in triple))
    if len(used)!=9:continue
    if any(all(b[2]==l or not b[1]&l for b in triple) for l in lines):continue
    choices.append((tuple(loc.index(x) for x in sorted(set(loc)-used)),
                    tuple((loc.index(b[0]),tuple(loc.index(x) for x in sorted(b[1]))) for b in (p,q))))
assert len(choices)==27
shorts=[tuple(x) for x,_ in choices]
qcache={}
def quotient_reps(Q):
    ids=qcache.get(Q)
    if ids is not None:return ids
    seen=set(Q); ret=[]
    for v in range(1,N):
        if v in seen:continue
        ret.append(v)
        for x in Q:
            seen.add(add(v,x));seen.add(add(negative[v],x))
    assert len(ret)==121 and len(seen)==N
    qcache[Q]=ret
    return ret

def reject(h):
    d,s=divmod(h,N)
    if s==0:
        assert d in H and H[d]==1 and sum(v==0 for v in H.values())==4
        assert allowed(d,0)
        return [0,0,0]
    assert s!=d and s!=negative[d]
    small=[add(x,y) for y in [0,s,negative[s]] for x in [0,d,negative[d]]]
    assert len(set(small))==9
    Q=tuple(sorted(small))
    assert all(allowed(a,s) for a in (d,rep[add(d,s)],rep[add(d,negative[s])]))
    reasons=[0,0,0]
    for v in quotient_reps(Q):
        v3=[0,v,negative[v]]
        dirs=[rep[add(small[i%9],v3[i//9])] for i in loc]
        assert len(set(dirs))==13 and dirs[loc.index(1)]==d and dirs[loc.index(3)]==rep[s]
        shared=[x for x in dirs if x in H]
        if len(shared)!=13 and (len(shared)>1 or any(H[x] for x in shared)):
            reasons[0]+=1
            continue
        short_allowed=[allowed(a,0) for a in dirs]
        useful=[i for i,S in enumerate(shorts) if all(short_allowed[j] for j in S)]
        if not useful:
            reasons[1]+=1
            continue
        table={}
        def group(g):
            if g not in table:
                hole,arms=g
                n=dirs[hole]
                table[g]=any(all(allowed(dirs[i],total) for i in arms) for total in (n,negative[n]))
            return table[g]
        for i in useful:
            if all(group(g) for g in choices[i][1]):
                raise ValueError(f'carrier found for {h} with generator {v}')
        reasons[2]+=1
    assert sum(reasons)==121
    return reasons
rows=[[h,*reject(h)] for h in rejected['canonical_keys']]
totals=[sum(r[i] for r in rows) for i in [1,2,3]]
print(json.dumps(dict(input_sha256=rejected['input_signed_sha256'],projection_sha256=rejected['bitmask_sha256'],
                      condition='D112=1637',new_signed_families=len(rows),ambient_line_quotients=len(qcache),
                      local_partitions_per_prescribed_long_triple=len(choices),
                      new_short_directions=[r[0]//N for r in rows if r[0]%N==0],
                      all_candidate_planes=sum(totals),terminal_counts=totals,
                      legend=['canonical signed family','forbidden intersection','no available four shorts','no pair of available remaining long orbits'],
                      independently_checked=rows),separators=(',',':')))
