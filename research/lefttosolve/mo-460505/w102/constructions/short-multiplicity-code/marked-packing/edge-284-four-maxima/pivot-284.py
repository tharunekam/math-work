import json
from itertools import combinations
from collections import Counter
from pathlib import Path
d=__import__('runpy').run_path('canonical-284.py')
D=d['D']; pw=d['pw']; rep=d['rep']; basis=d['universe'].tolist()
import numpy as np
add=rep[(D[:,None,:]+D[None,:,:])%3@np.array(pw)];sub=rep[(D[:,None,:]-D[None,:,:])%3@np.array(pw)]; A=add.tolist(); B=sub.tolist()
src=json.loads(Path("rank6-canonical-284.json").read_text())
shapes=json.loads(Path("templates-284.json").read_text())
def prepare(X,blocks):
 S=set(X);pairmap={}
 owners={}
 for n,bb in enumerate(blocks):
  for i,j in combinations(bb,2):pairmap[frozenset((i,j))]=n
 for i,j in combinations(range(len(X)),2):
  u,v=X[i],X[j]
  for y in [A[u][v],B[u][v]]:
   assert y not in S
   t=pairmap.get(frozenset((i,j)))
   if t is None and min(i,j)<4:t=6+min(i,j)
   if t is not None:assert y not in owners or owners[y]==t;owners[y]=t
 secants={y for u,v in combinations(X,2) for y in (A[u][v],B[u][v])}
 return S,owners,secants
def candidates(X,blocks,want_pivot):
 S,owners,secants=prepare(X,blocks);out=[]
 for p in basis:
  if p in S or p in secants or p in owners:continue
  if want_pivot:
   if any(y in owners for u in X for y in (A[u][p],B[u][p])):continue
   out.append(p)
  else:
   new={}
   for h,u in enumerate(X[:4]):
    for y in (A[u][p],B[u][p]):
     if y in owners and owners[y]!=6+h: break
     if y in new and new[y]!=6+h:break
     new[y]=6+h
    else:continue
    break
   else:out.append((p,new))
 return out
stats={};worlds=[]
for i,r in enumerate(src):
 X=r["points"]; blocks=shapes[r["shape"]]["blocks"]
 I=candidates(X,blocks,True); optional=candidates(X,blocks,False)
 pairs=[]
 for (a,h1),(b,h2) in combinations(optional,2):
  if A[a][b] in X or B[a][b] in X:continue
  if a in h2 or b in h1:continue
  if any(q in h2 and h2[q]!=v for q,v in h1.items()):continue
  pairs.append((a,b))
 worlds.append(dict(index=i,inside_pivots=I,outside_pivot_extra_pairs=pairs))
stats=dict(configurations=len(src),inside_pivot_possible=sum(bool(r["inside_pivots"]) for r in worlds),inside_pivots=sum(len(r["inside_pivots"]) for r in worlds),outside_possible=sum(bool(r["outside_pivot_extra_pairs"]) for r in worlds),outside_pairs=sum(len(r["outside_pivot_extra_pairs"]) for r in worlds))
print(stats)
Path("rank6-pivot-284.json").write_text(json.dumps(dict(stats=stats,rows=worlds))+"\n")
