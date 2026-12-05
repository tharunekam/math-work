"""Search a 139-cell interval after proving its four singleton bands and exact six-red center."""
from pathlib import Path
import sys,time,json
from collections import Counter
n=139
groups=[range(3,17),range(20,34),range(37,102),range(105,119),range(122,136)]
mask=lambda it:sum(1<<x for x in it)
parts=[mask(g) for g in groups];U=sum(parts)
ids={p:j for j,g in enumerate(groups) for p in g}
allblue=[mask(a+t*d for t in range(17)) for d in range(1,9) for a in range(n-16*d)]
forb=[[0]*n for _ in range(n)]
for a in range(n):
 for b in range(n):
  if a==b:continue
  vals={2*a-b,2*b-a}
  if (a+b)%2==0:vals.add((a+b)//2)
  forb[a][b]=mask(x for x in vals if 0<=x<n)
score=Counter();begin=time.monotonic()
def visit(av,selected,masks,gcounts,room):
 score['nodes']+=1
 if score['nodes']%100000==0:print('progress',score['nodes'],round(time.monotonic()-begin,2),flush=True)
 if not masks:return True
 used=0;budget=0;bs=18;best=0
 for row in masks:
  v=row&av;num=v.bit_count()
  if num==0:score['empty']+=1;return False
  if num<bs:bs=num;best=v
  if not used&v:
   used|=v;budget+=1
   if budget>room:score['packing']+=1;return False
 if room<=0:return False
 nodes=0
 while best:
  x=best&-best;best-=x;av-=x;i=x.bit_length()-1;j=ids[i]
  new=av;count=gcounts[j]+1
  if count==([1,1,6,1,1][j]):new&=~parts[j]
  for h in selected:new&=~forb[h][i]
  if j==3:new&=~mask(range(122+i-105+1,136))
  if j==4:new&=~mask(range(105,105+i-122))
  if j==0:new&=~mask(range(20+i-3+1,34))
  if j==1:new&=~mask(range(3,3+i-20))
  nt=gcounts[:];nt[j]=count
  if visit(new,selected+[i],[r for r in masks if not r&x],nt,room-1):return True
 return False
sat=visit(U,[],allblue,[0]*5,10)
print(json.dumps({'sat':sat,'counts':dict(score),'seconds':round(time.monotonic()-begin,3)},sort_keys=True))
