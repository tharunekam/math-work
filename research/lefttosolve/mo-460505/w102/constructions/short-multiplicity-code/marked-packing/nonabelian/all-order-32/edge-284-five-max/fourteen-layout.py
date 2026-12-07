"""Five maxima and eleven lights, with one missed neighbour per maximum."""
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
import json
V=list(combinations(range(5),2)); E=[(i,j) for i,j in combinations(range(10),2) if set(V[i]).isdisjoint(V[j])]
vperms=[[V.index(tuple(sorted(p[x] for x in e))) for e in V] for p in permutations(range(5))]
eperms=[[E.index(tuple(sorted((p[i],p[j])))) for i,j in E] for p in vperms]
def image(mask,perm):
 return sum(1<<v for i,v in enumerate(perm) if mask&(1<<i))
def feasible_misses(edges, singles,zeros):
 # A singleton mark has at least one missing maximum outside its pair.
 # A mark outside the ten blocks must miss at least two maxima.
 choices=[]
 for i,c in enumerate(singles):
  remaining=set(range(5))-set(V[i])
  choices.extend([[1<<j for j in remaining] for _ in range(c)])
 choices.extend([[2**a+2**b for a,b in combinations(range(5),2)] for _ in range(zeros)])
 possible={0}
 for candidates in choices:
  possible={x|y for x in possible for y in candidates if not x&y}
 return bool(possible)
cases=[]
for nedge in range(6,11):
 for edges in combinations(range(15),nedge):
  Eset=tuple(E[i] for i in edges);deg=Counter(v for e in Eset for v in e)
  if max(deg.values())>2:continue
  M=sum(1<<i for i in edges)
  images=[image(M,p) for p in eperms]
  if min(images)!=M:continue
  keep=[p for p,t in zip(vperms,images) if t==M]
  for singles in product(*(range(3-deg[i]) for i in range(10))):
   zeros=11-nedge-sum(singles)
   if zeros<0 or sum(singles)+2*zeros>5:continue
   if not feasible_misses(edges,singles,zeros):continue
   if min(tuple(singles[p[i]] for i in range(10)) for p in keep)!=singles:continue
   blocks=[list(v) for v in V];h=5
   for i,j in Eset:blocks[i].append(h);blocks[j].append(h);h+=1
   for i,c in enumerate(singles):
    for _ in range(c):blocks[i].append(h);h+=1
   assert h+zeros==16
   complete=[b for b in blocks if len(b)==4]
   cases.append(dict(edges=edges,singletons=singles,absent_lights=zeros,blocks=blocks,all_light_blocks=complete))
print('templates',len(cases),'signed rows',Counter(len(c['all_light_blocks']) for c in cases),'numbers absent',Counter(c['absent_lights'] for c in cases))
Path('five-max-284-light-arrangements.json').write_text(json.dumps(cases,separators=(',',':'))+'\n')
