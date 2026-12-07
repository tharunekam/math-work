from pathlib import Path
from itertools import combinations
from collections import Counter
import json,sys
for inputfile in sys.argv[1:]:
 data=json.loads(Path(inputfile).read_text());T=data['T'];P=list(map(set,data['classes']))
 assert len(T)==117 and len(P)==39 and all(len(set(r))==3 for r in T)
 assert len({p for r in T for p in combinations(sorted(r),2)})==351
 assert all(len(r)==9 and set(sum([list(T[z]) for z in r],[]))==set(range(27)) for r in P)
 assert all(len(r&s)<=1 for r,s in combinations(P,2))
 assert Counter(x for r in P for x in r)==Counter({x:3 for x in range(117)})
 pairs=[(i,j) for i,j in combinations(range(39),2) if P[i].isdisjoint(P[j])]
 G=[{y for y in range(39) if y!=x and P[x].isdisjoint(P[y])} for x in range(39)]
 assert len(pairs)==390 and all(len(s)==20 for s in G)
 ix={p:n for n,p in enumerate(pairs)};cliques=[]
 def grow(S,R):
  if len(S)==6:cliques.append(tuple(S));return
  for i,x in enumerate(R):
   if len(S)+len(R)-i<6:break
   grow(S+[x],[y for y in R[i+1:] if y in G[x]])
 grow([],list(range(39)))
 masks=[sum(1<<ix[p] for p in combinations(c,2)) for c in cliques]
 by=[[j for j,m in enumerate(masks) if m>>i&1] for i in range(390)]
 print(inputfile,'cliques',len(cliques),'edge degrees',dict(sorted(Counter(map(len,by)).items())),flush=True)
 comp=[sum(1<<j for j,t in enumerate(masks) if i!=j and not m&t) for i,m in enumerate(masks)]
 best=[]; nodes=0
 def expand(P0,C):
  global best,nodes
  nodes+=1
  if len(C)+P0.bit_count()<=len(best):return
  color=0;order=[];colors=[]
  pool=P0
  while pool:
   color+=1;avail=pool
   while avail:
    b=avail&-avail;i=b.bit_length()-1
    order.append(i);colors.append(color);pool^=b;avail&=~(b|comp[i])
  for j in range(len(order)-1,-1,-1):
   if len(C)+colors[j]<=len(best):return
   i=order[j];N=P0&comp[i];D=C+[i]
   if N:expand(N,D)
   elif len(D)>len(best):best=D
   P0^=1<<i
 expand((1<<len(masks))-1,[])
 extra=[cliques[k] for k in best]
 B=[list(T[i])+[27+j for j,p in enumerate(P) if i in p] for i in range(117)]+[[27+x for x in c] for c in extra]
 count=Counter(p for r in B for p in combinations(sorted(r),2))
 assert all(len(set(r))==6 for r in B) and max(count.values())==1 and len(count)==15*len(B)
 f=Path(inputfile).with_suffix('.packing.json');f.write_text(json.dumps(dict(blocks=B,section=list(range(13)),arc=list(range(27)),maximal_extra=len(best),clique_nodes=nodes,uncovered=2145-len(count),exterior=extra)))
 print('packing',len(B),'extra',len(best),'nodes',nodes,'uncovered',2145-len(count),flush=True)
