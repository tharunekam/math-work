"""Check a cover of all H7 odd candidates by small conflict cliques."""
import hashlib, json, random
from functools import cache
from itertools import combinations
from pathlib import Path
p, g, phase = 1009, 11, 504
mod = p*(p-1)
base = Path(__file__).resolve().parent
original = (base / 'D1-lifted-1066.txt').read_bytes()
a=list(map(int,original.split()))
f=[x//2 for x in a if x%2==0]
assert len(f)==105 and max(2*x for x in f)<=8*4**7
ds={abs(x-y) for x,y in combinations(f,2)}
ss={x+y for x in f for y in f}
b=[i+(p-1)*((i-pow(g,i,p))%p) for i in range(p-1)]
bs={(x-b[phase])%mod for x in b}
assert all(((x-1)//2)%mod in bs for x in a if x%2)
vertices=sorted(t for t in bs if 2*t+1<=8*4**7 and 2*t+1 not in ss)
def edge(u,v):return abs(u-v) in ds or u+v+1 in ss
adj={u:{v for v in vertices if u!=v and edge(u,v)} for u in vertices}
rng=random.Random(1191)
best=None
for i in range(10000):
    unused=set(vertices);cliques=[]
    while unused:
        candidates=unused.copy();clique=[]
        while candidates:
            score=lambda v: len(candidates&adj[v])+rng.random()*2.2
            v=max(sorted(candidates),key=score);clique.append(v);unused.remove(v)
            candidates &= adj[v]
        cliques.append(sorted(clique))
    if best is None or len(cliques)<len(best):best=cliques
    if len(best)<=22:break
assert sorted(x for c in best for x in c)==vertices
assert all(edge(u,v) for c in best for u,v in combinations(c,2))
assert 105+len(best)<129
assert vertices[0] == 0
# The first cap forces mark 1, i.e. odd index zero. Once it is included,
# the fixed even marks meet every earlier quota through H6.
assert all(1+sum(2*x<=(j+1)*4**j for x in f)>=1+(1<<j) for j in range(7))
mask_adj=[sum(1<<i for i,v in enumerate(vertices) if v in adj[u]) for u in vertices]
@cache
def maximum_independent(mask):
    if not mask:return 0
    ids=[i for i in range(len(vertices)) if mask>>i&1]
    i=max(ids,key=lambda j:(mask & mask_adj[j]).bit_count())
    if not mask & mask_adj[i]: return len(ids)
    remaining=mask ^ (1<<i)
    return max(maximum_independent(remaining),1+maximum_independent(remaining & ~mask_adj[i]))
full=(1<<len(vertices))-1
optimum=1+maximum_independent(full & ~(mask_adj[0]|1))
assert optimum==17
output={'exact_odd_maximum_with_forced_zero':optimum,'exact_total_with_earlier_caps':105+optimum,'lift_sha256':hashlib.sha256(original).hexdigest(),'prime':p,'generator':g,'phase_index':phase,'period':mod,'cutoff':8*4**7,'eligible_odd_indices':len(vertices),'even_marks':len(f),'clique_cover_size':len(best),'total_upper_bound':105+len(best),'required':129,'cliques_of_odd_indices':best}
assert output == json.loads((base / 'blocked-lift-h7.json').read_text())
print({k:v for k,v in output.items() if k!='cliques_of_odd_indices'})
