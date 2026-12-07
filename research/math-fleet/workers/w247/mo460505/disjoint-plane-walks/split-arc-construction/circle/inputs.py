from pathlib import Path
from itertools import combinations
from collections import defaultdict
import json
cases=json.loads(Path('c3-double-split.json').read_text())
mixed=[(c,13+c,26) if i==0 else (c,13+(c-i)%13,13+(c+i)%13) for c in range(13) for i in range(7)]
emap={tuple(sorted(t[1:])):(t[0],26+j) for j,t in enumerate(mixed)}
C=defaultdict(list)
def matching(left,mask,chosen):
 if not left:
  C[mask].append(tuple(chosen));return
 x=left[0]
 for y in left[1:]:
  c,i=emap[x,y]
  if not (mask>>c)&1:matching([t for t in left[1:] if t!=y],mask|(1<<c),chosen+[i])
matching(list(range(13,27)),0,[])
act=lambda x:3*x%13 if x<13 else 13+3*(x-13)%13 if x<26 else 26
for h,(kind,S) in enumerate(cases):
 T=[tuple(sorted(t)) for t in S+mixed]; ti={v:i for i,v in enumerate(T)}
 g=[ti[tuple(sorted(act(x) for x in t))] for t in T]
 classes=set()
 for i,l in enumerate(S):
  for j,q in enumerate(S[:i]):
   if set(l).intersection(q):continue
   mask=sum(1<<x for x in set(range(13))-set(l)-set(q))
   for m in C[mask]:classes.add(tuple(sorted((i,j)+m)))
 seen=set();orbits=[]
 def image(row):return tuple(sorted(g[i] for i in row))
 for v in sorted(classes):
  if v in seen:continue
  orb=sorted(set([v,image(v),image(image(v))]));assert set(orb)<=classes
  seen.update(orb)
  if any(len(set(s)&set(t))>1 for s,t in combinations(orb,2)):continue
  if len(orb)==3:orbits.append(orb)
 print(h,len(orbits))
 for orbit in orbits:
  print(*[t for c in orbit for t in c])
