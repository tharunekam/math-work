from sparse_transport import *
from functools import lru_cache
def corner(W):
 bad=[(i,j,x) for i,r in enumerate(W) for j,x in enumerate(r) if x<0]
 if not bad:return ('p',)
 I=max(i for i,j,x in bad);J=max(j for i,j,x in bad)
 # omit the central crossing cell if negative
 if sum(x for r in W[I:] for x in r[J:] if x>0)>=-sum(x for i,j,x in bad):return ('s',I,J)
 return None
def partition(W):
 h,w=len(W),len(W[0])
 @lru_cache(None)
 def find(a,b,c,e):
  R=[r[c:e] for r in W[a:b]]
  x=corner(R)
  if x:return x
  if all(oneline(r) for r in R):return ('r',)
  if all(oneline(col) for col in zip(*R)):return ('c',)
  if sum(map(sum,R))<0:return None
  for i in range(a+1,b):
   if (x:=find(a,i,c,e)) and (y:=find(i,b,c,e)):return ('u',i,x,y)
  for j in range(c+1,e):
   if (x:=find(a,b,c,j)) and (y:=find(a,b,j,e)):return ('v',j,x,y)
  return None
 return find(0,h,0,w)
if __name__=='__main__':
 c=Counter();bad=[];cases=[]
 for ix,r in enumerate(records):
  if r['method']!='degree' or ix in (404,405,424,425) or ix>=443:continue
  for d in range(2,3*r['g']+1):
   W=getw(r,d)
   if modes(W)!='joint' or corner(W):continue
   p=partition(W);c[bool(p)]+=1
   if not p:bad.append((ix,d))
   else:cases.append((ix,d,p))
 print(c,bad)
 (root/'partition-joint-witness.json').write_text(json.dumps(cases))
