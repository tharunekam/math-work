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
 nodes=0;witness=None
 def pack(rem,choices):
  global nodes,witness
  nodes+=1
  if not rem:witness=choices;return True
  best=None
  x=rem
  while x:
   b=x&-x;i=b.bit_length()-1;x^=b
   av=[j for j in by[i] if masks[j]&rem==masks[j]]
   if not av:return False
   if best is None or len(av)<len(best):best=av
  for j in best:
   if pack(rem^masks[j],choices+[j]):return True
  return False
 result=pack((1<<390)-1,[])
 if result:
  B=[list(T[i])+[27+j for j,p in enumerate(P) if i in p] for i in range(117)]+[[27+x for x in cliques[j]] for j in witness]
  assert len(B)==143 and all(len(b)==6 and len(set(b))==6 for b in B)
  count=Counter(p for r in B for p in combinations(sorted(r),2));assert len(count)==2145 and set(count.values())=={1}
  assert len([r for r in B if len(set(r)&set(range(13)))==3])==26
  f=Path(inputfile).with_suffix('.design.json');f.write_text(json.dumps({'blocks':B,'section':list(range(13)),'arc':list(range(27)),'classes':data['classes']}))
 print('completed',result,'nodes',nodes,flush=True)
