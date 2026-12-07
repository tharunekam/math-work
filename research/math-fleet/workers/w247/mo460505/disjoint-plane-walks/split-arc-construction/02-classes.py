from itertools import combinations
from collections import Counter,defaultdict
from pathlib import Path
import json,time
F=range(13)
def tr(x,t):return (x+t)%13 if x<13 else 13+(x-13+t)%13 if x<26 else 26
def dev(r,t):return tuple(sorted(tr(x,t) for x in r))
dataset=json.loads(Path('c13-starter-inventory.json').read_text())
S=[tuple(r) for r in dataset['S']]
for num,starter in enumerate(dataset['starters']):
 mixed=[]
 for c in F:
  mixed.append((c,13+c,26))
  for u,v in starter:mixed.append(tuple(sorted([c,13+(c+u)%13,13+(c+v)%13])))
 edges={tuple(sorted(r[1:])):(r[0],j+26) for j,r in enumerate(mixed)}
 cache=defaultdict(list)
 def match(xs,mask,picked):
  if not xs:cache[mask].append(picked);return
  x=xs[0]
  for y in xs[1:]:
   c,i=edges[x,y]
   if not mask>>c&1:match([v for v in xs[1:] if v!=y],mask|(1<<c),picked+[i])
 match(list(range(13,27)),0,[])
 for S in [S]:
  T=S+mixed;idx={tuple(r):i for i,r in enumerate(T)};move=[idx[dev(r,1)] for r in T]
  def shift(c):return tuple(sorted(move[i] for i in c))
  classes=[]
  for i,a in enumerate(S):
   for j,b in enumerate(S[:i]):
    if set(a)&set(b):continue
    m=sum(1<<x for x in set(F)-set(a)-set(b))
    for q in cache[m]:classes.append(tuple(sorted([i,j]+q)))
  classset=set(classes);orbits=[];done=set()
  for row in classes:
   if row in done:continue
   o=[row]
   for _ in range(12):o.append(shift(o[-1]))
   assert all(y in classset for y in o) and len(set(o))==13
   done.update(o)
   memo=Counter(p for c in o for p in combinations(c,2))
   if max(memo.values())>1:continue
   stats=Counter(x for c in o for x in c)
   if max(stats.values())<=3:orbits.append((o,set(memo),stats))
  print('model',num,'classes',len(classes),'orbits',len(done)//13,'surviving',len(orbits),flush=True)
  hits=0;todo=[]
  for i,(A,P,u) in enumerate(orbits):
   for j,(B,Q,v) in enumerate(orbits[:i]):
    if P&Q:continue
    W=u+v
    if max(W.values())>3:continue
    for k,(C,R,w) in enumerate(orbits[:j]):
     if P&R or Q&R or any(W[x]+w[x]!=3 for x in range(117)):continue
     allc=A+B+C;hits+=1
     assert len(allc)==39 and all(len(set(c)&set(d))<=1 for c,d in combinations(allc,2))
     out=dict(S=S,T=T,classes=allc,orbits=[i,j,k]);p=Path('c13-arc-classes-'+str(num)+'-'+str(hits)+'.json');p.write_text(json.dumps(out))
     print('POSITIVE OUTER CLASSES',p,flush=True)
  print('transversal systems',num,hits,flush=True)
