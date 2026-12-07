from itertools import permutations,combinations,product
from collections import Counter
from pathlib import Path
import json
V=list(combinations(range(6),2));H=set(range(6))
def edge(a,b):return V.index(tuple(sorted((a,b))))
M=[x for x in combinations(range(15),3) if len(set.union(*(set(V[i]) for i in x)))==6]
P=list(permutations(range(6)));vp=[[edge(p[a],p[b]) for a,b in V] for p in P]
objects={};raw=Counter()
def record(T,L,single):
 # T are blocks of 3 maxima. Each light is a set of indices into the high-occupancy hosts.
 # The omitted one-max or zero-max block at special lights is uniquely forced by remaining maxima.
 masks=[tuple(sorted(x)) for x in T]
 tris=[frozenset(t) for t in masks]
 high=[tuple(x) for x in V if not any(set(x)<=t for t in tris)]+masks
 blocks=[list(row) for row in high]
 for j,choice in enumerate(L):
  for b in choice:blocks[b].append(6+j)
 if any(len(b)>4 for b in blocks):return
 # Canonicalize via maximal labels only; analogous light sets are unlabeled.
 stable=[(perm,p) for perm,p in zip(P,vp) if {tuple(sorted(perm[i] for i in t)) for t in masks}==set(masks)]
 imgs=[]
 for perm,p in stable:
  induced=[high.index(tuple(sorted(perm[i] for i in row))) for row in high]
  imgs.append(tuple(sorted(tuple(sorted(induced[v] for v in l)) for l in L)))
 key=(tuple(masks),min(imgs))
 if key not in objects:objects[key]=dict(triples=T,blocks=blocks,light_high_hosts=L)
 raw[len(T)]+=1
def layouts(T):
 tris=[set(t) for t in T]
 high=[tuple(e) for e in V if not any(set(e)<=t for t in tris)]+list(T)
 triids=[i for i,h in enumerate(high) if len(h)==3]
 light_types=[]
 for n in [2,3]:
  for choice in combinations(range(len(high)),n):
   whole=list(sum((high[c] for c in choice),()))
   if len(set(whole))!=len(whole):continue
   left=6-len(whole)
   if left>3-n:continue
   if n==2 and not any(j in triids for j in choice):continue
   light_types.append(choice)
 if not T:
   for who in combinations(light_types,7):
    if max(Counter(x for t in who for x in t).values())<=2:record(T,who,0)
 else:
  regular=[c for c in light_types if not set(c)&set(triids)]
  special=[c for c in light_types if set(c)&set(triids)]
  for ns in range(1,len(T)+1):
   for spec in combinations(special,ns):
    triuses=Counter(x for p in spec for x in p if x in triids)
    if max(triuses.values(),default=0)>1:continue
    for rest in combinations(regular,7-ns):
     who=spec+rest
     count=Counter(x for c in who for x in c)
     if any(used>4-len(high[x]) for x,used in count.items()):continue
     record(T,who,0)
for T in [[],[(0,1,2)],[(0,1,2),(3,4,5)],[(0,1,2),(0,3,4)]]:layouts(T)
r=list(objects.values())
print('orbits',Counter(len(z['triples']) for z in r),'raw',raw,'full-positive rows',Counter(sum(len(b)==4 for b in z['blocks']) for z in r))
Path('layouts.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
R=[dict(blocks=[b for b in z['blocks'] if len(b)==4],templates=[i]) for i,z in enumerate(r)]
Path('five-max-284-reduced.json').write_text(json.dumps(R)+'\n')
with open('five-max-284-sign-input.txt','w') as f:
 for q in R:print(len(q['blocks']),*[x for b in q['blocks'] for x in b],file=f)
