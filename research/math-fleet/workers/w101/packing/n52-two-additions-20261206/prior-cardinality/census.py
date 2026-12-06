from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import json
S=198
seed=[tuple(map(int,l.split())) for l in open('seed.txt')]
L={t[0] for t in seed}; B={n for n,x,y,w,h in seed if x in (0,S-w) or y in (0,S-h)};C={40,43,47,51}; I=L-B
# Distinct domain: add one boundary tile, keep all 14 old boundary tiles,
# allow zero or one corner exchange. For the second domain keep all corner
# labels and exchange two noncorner boundary labels for one interior label.
smaller=[]
for a in combinations(sorted(B-C),2):
 for n in sorted(I):
  b=B-set(a)|{n}; need=4*S-sum(b)-sum(C)-4
  assert not 0<=need<=len(b)-4
  smaller.append((a,n,need))
rows=[]; arith=0; impossible=0; feasible_sets=0
for n in sorted(I):
 b=B|{n}
 for c in combinations(sorted(b),4):
  if len(set(c)&C)<3: continue
  need=4*S-sum(b)-sum(c)-4
  if not 0<=need<=len(b)-4: impossible+=1;continue
  arith+=1
  e=sorted(b-set(c)); M=(1<<len(e))-1
  sums=[0]*(M+1); pops=[0]*(M+1)
  for m in range(1,M+1):
   k=m&-m; sums[m]=sums[m^k]+e[k.bit_length()-1];pops[m]=pops[m^k]+1
  @lru_cache(None)
  def masks(t):return [m for m in range(M+1) if sums[m]<=t<=sums[m]+pops[m]]
  @lru_cache(None)
  def pairs(a,b):return Counter(x|y for x in masks(a) for y in masks(b) if not x&y)
  f=False
  for tail in permutations(c[1:]):
   if tail[0]>tail[-1]:continue
   cs=(c[0],)+tail
   for r in range(16):
    w=[v+((r>>i)&1) for i,v in enumerate(cs)];h=[2*v+1-z for v,z in zip(cs,w)]
    t=[S-w[0]-w[1],S-h[1]-h[2],S-w[2]-w[3],S-h[3]-h[0]]
    a,d=pairs(t[0],t[2]),pairs(t[1],t[3]); count=sum(k*d[M^m] for m,k in a.items())
    if count: rows.append((*cs,r,n,count));f=True
  feasible_sets+=f
# Prioritize smaller arithmetic domains, then zero-corner swaps.
rows.sort(key=lambda r:(r[-1],len(set(r[:4])-C),r))
with open('domains.txt','w') as f:
 for r in rows:print(*r,file=f)
summary=dict(smaller_domain=len(smaller),larger_perimeter_impossible=impossible,larger_perimeter_possible=arith,larger_partition_possible=feasible_sets,oriented_domains=len(rows),partitions=sum(r[-1] for r in rows))
print(summary);json.dump(summary,open('census.json','w'),indent=2)
json.dump(smaller,open('smaller.json','w'))
