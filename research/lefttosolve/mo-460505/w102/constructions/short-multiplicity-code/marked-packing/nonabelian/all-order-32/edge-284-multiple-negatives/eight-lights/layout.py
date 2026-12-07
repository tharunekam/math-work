from itertools import permutations,combinations
from collections import Counter
from pathlib import Path
import json
V=list(combinations(range(5),2));E=[(i,j) for i,j in combinations(range(10),2) if set(V[i]).isdisjoint(V[j])]
P=[[V.index(tuple(sorted((p[a],p[b])))) for a,b in V] for p in permutations(range(5))]
ep=[[E.index(tuple(sorted((p[i],p[j])))) for i,j in E] for p in P]
cases=[];sub=[]
for H in combinations(range(15),8):
 e=tuple(E[x] for x in H); ds=Counter(i for edge in e for i in edge)
 if max(ds.values())>2:continue
 if min(tuple(sorted(p[i] for i in H)) for p in ep)!=H:continue
 b=[list(v) for v in V]
 for j,(x,y) in enumerate(e):b[x].append(5+j);b[y].append(5+j)
 cases.append(dict(positive_pairs=b,edges=e))
# A three-maximum block on {0,1,2} leaves seven maximum-pair blocks.
# Their two light slots must give a 2-factor using only disjoint pairs.
I=[i for i,v in enumerate(V) if not set(v)<={0,1,2}]
ee=[(i,j) for i,j in E if i in I and j in I]
assert not any(all(sum(i in p for p in q)==2 for i in I) for q in combinations(ee,7))
Path('layouts.json').write_text(json.dumps(cases,separators=(',',':'))+'\n')
R=[dict(blocks=[b for b in v['positive_pairs'] if len(b)==4],templates=[i]) for i,v in enumerate(cases)]
Path('five-max-284-reduced.json').write_text(json.dumps(R)+'\n')
with open('five-max-284-sign-input.txt','w') as f:
 for q in R:print(len(q['blocks']),*[x for b in q['blocks'] for x in b],file=f)
print('orbits',len(cases),Counter(len(q['blocks']) for q in R))
