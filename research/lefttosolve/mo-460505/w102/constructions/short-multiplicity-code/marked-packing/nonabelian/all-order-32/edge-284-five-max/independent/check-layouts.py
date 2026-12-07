"""Regenerate the two quotients by explicit orbit deletion and Hall's criterion."""
import itertools as it
import json,sys
from pathlib import Path
from collections import Counter
from functools import lru_cache
P=Path(sys.argv[1])
V=list(it.combinations(range(5),2))
masks=[sum(1<<j for j in v) for v in V]
E=[(i,j) for i,j in it.combinations(range(10),2) if masks[i]&masks[j]==0]
G=list(it.permutations(range(5)))
GV=[[V.index(tuple(sorted((g[i],g[j])))) for i,j in V] for g in G]
GE=[[E.index(tuple(sorted((v[i],v[j])))) for i,j in E] for v in GV]
def act(bits,perm):
    return sum(1<<perm[i] for i in range(len(perm)) if bits>>i&1)
def covers(singles,absent):
    domains=[31^masks[i] for i,k in enumerate(singles) for _ in range(k)]+[31]*(2*absent)
    for n in range(1,len(domains)+1):
        for subset in it.combinations(domains,n):
            union=0
            for d in subset:union |= d
            if union.bit_count()<n:return False
    return True
seen=set();ours=set()
for mask in range(1<<15):
    if mask in seen or not 6<=mask.bit_count()<=10:continue
    deg=[0]*10
    for k,(a,b) in enumerate(E):
        if mask>>k&1:deg[a]+=1;deg[b]+=1
    if max(deg)>2:continue
    orbit=[act(mask,p) for p in GE]
    assert min(orbit)==mask
    seen.update(orbit)
    stabilizer=[p for m,p in zip(orbit,GV) if m==mask]
    remaining=11-mask.bit_count()
    for S in it.product(*(range(3-d) for d in deg)):
        z=remaining-sum(S)
        if z<0 or sum(S)+2*z>5 or not covers(S,z):continue
        canonical=min(tuple(S[v] for v in p) for p in stabilizer)
        ours.add((mask,canonical))
cases=json.loads((P/'five-max-284-light-arrangements.json').read_bytes())
theirs={(sum(1<<e for e in c['edges']),tuple(c['singletons'])) for c in cases}
assert ours==theirs and len(cases)==len(ours)
# Encode retained full blocks by a subset of K5 edges and all eleven
# column incidence sets, including the indistinguishable empty columns.
def reduced(rows):
    ids=[V.index(tuple(sorted(row[:2]))) for row in rows]
    cols=[sum(1<<j for row,j in zip(rows,ids) if u in row[2:]) for u in range(5,16)]
    domain=sum(1<<j for j in ids)
    return canonical(domain,tuple(sorted(cols)))
@lru_cache(None)
def canonical(domain,cols):
    return min((act(domain,p),tuple(sorted(act(c,p) for c in cols))) for p in GV)
our_groups={}
for i,c in enumerate(cases):
    key=reduced([row for row in c['blocks'] if len(row)==4])
    our_groups.setdefault(key,set()).add(i)
ref=json.loads((P/'five-max-284-reduced.json').read_bytes())
assert len(ref)==len(our_groups) and all(our_groups[reduced(r['blocks'])]==set(r['templates']) for r in ref)
print(json.dumps({'layouts':len(ours),'isomorphism_classes':len(our_groups),'retained_row_counts':dict(sorted(Counter(len(z['blocks']) for z in ref).items()))}))
