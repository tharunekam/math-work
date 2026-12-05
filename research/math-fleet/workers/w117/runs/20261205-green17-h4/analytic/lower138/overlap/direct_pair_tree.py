"""Proof search for the weighted 102-cell inequality, following assignments of its two first red positions."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import time,json
w=[4,4,4,4,4,4,4,4,4,3,4,4,3,3,4,3,2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,-1]
weights=w+[0]+[-j for j in reversed(w)]
mask=lambda it:sum(1<<i for i in it)
W=mask(range(37,102));levels=[(k,mask((i+37 for i in range(65) if weights[i]==k))) for k in sorted(set(weights))]
P=[mask(a+t*d for t in range(17)) for d in range(1,7) for a in range(102-16*d)]
def bitlist(m):
 while m:
  b=m&-m; m-=b; yield b.bit_length()-1
forb=[[0]*102 for _ in range(102)]
for i in range(102):
 for j in range(102):
  if i==j:continue
  v={2*i-j,2*j-i}
  if (i+j)%2==0:v.add((i+j)//2)
  forb[i][j]=mask((x for x in v if 37<=x<102))
def lowweight(av,room):
 total=0
 for val,group in levels:
  z=min(room,(group&av).bit_count());total+=z*val;room-=z
  if room<=0:return total
 return 10**5
def solve(a,b):
 C=Counter()
 def visit(av,rows,selected,room,score):
  C['nodes']+=1
  if score+lowweight(av,room)>0:C['weight']+=1;return False
  used=0;lb=0;best=0;bestsize=18
  for r in rows:
   v=r&av;size=v.bit_count()
   if not size:C['empty']+=1;return False
   if size<bestsize:best=v;bestsize=size
   if not used&v:
    used|=v;lb+=1
    if lb>room:C['packing']+=1;return False
  if not rows:
   C['short-cover']+=1
   if room==0:return True
   best=av
  for i in bitlist(best):
   x=1<<i;av-=x;child=av
   for j in selected:child&=~forb[i][j]
   if visit(child,[r for r in rows if not r&x],selected+[i],room-1,score+weights[i-37]):return True
  return False
 sel=(1<<a)|(1<<b);r=visit(W&~forb[a][b],[s for s in P if not s&sel],[a,b],6,0)
 assert not r,(a,b)
 return C
start=time.monotonic();rows=[]
for a in range(3,17):
 for b in range(20,34):
  if b-20>a-3:continue
  c=solve(a,b);rows.append((a,b,c))
total=sum((r[2] for r in rows),Counter())
print(json.dumps({'cases':len(rows),'nodes':dict(total),'largest':max((r[2]['nodes'],r[0],r[1]) for r in rows),'elapsed':round(time.monotonic()-start,3),'per_pair':[(a,b,dict(c)) for a,b,c in rows]},sort_keys=True))
