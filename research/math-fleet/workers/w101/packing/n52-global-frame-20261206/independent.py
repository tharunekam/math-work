"""Independent perimeter enumeration: unordered label subsets/orientation choices first, then permutations and mask joins."""
import itertools as I,functools as F,json,sys
from collections import Counter
S=198
seed=[tuple(map(int,l.split())) for l in open('seed.txt')]
edge=sorted(n for n,x,y,w,h in seed if (x in (0,S-w) or y in (0,S-h)) and not (x in (0,S-w) and y in (0,S-h)))
interior=sorted(n for n,x,y,w,h in seed if x not in (0,S-w) and y not in (0,S-h))
assert len(edge)==10 and len(interior)==18
assert sum(n*(n+1) for n,*_ in seed)==S*S
@F.lru_cache(None)
def words(target):
 out=[]
 for k in range(1,len(edge)+1):
  for ids in I.combinations(range(len(edge)),k):
   delta=target-sum(edge[i] for i in ids)
   if not 0<=delta<=k:continue
   mask=sum(1<<i for i in ids)
   for long in I.combinations(ids,delta):
    z=[(edge[i],edge[i]+(i in long),edge[i]+(i not in long)) for i in ids]
    for p in I.permutations(z):out.append((mask,p))
 return out
def collide(a,b):
 _,x,y,w,h=a;_,X,Y,W,H=b
 return x<X+W and X<x+w and y<Y+H and Y<y+h
def positions(word,s,at):
 out=[]
 for n,d,e in word:
  if s==0:t=(n,at,0,d,e)
  elif s==1:t=(n,S-e,at,e,d)
  elif s==2:t=(n,S-at-d,S-e,d,e)
  else:t=(n,0,S-at-d,e,d)
  out.append(t);at+=d
 return out
order=int(sys.argv[1]) if len(sys.argv)>1 else 0
corner_order=[(40,47,51,43),(40,43,47,51),(40,47,43,51)][order]
cnt=[]; reach={0}
for n in interior:reach|={v+d for v in reach for d in (n,n+1) if v+d<=S}
for r in range(16):
 cs=[]
 for j,n in enumerate(corner_order):
  w=n+((r>>j)&1);h=2*n+1-w;cs.append((n,S-w if j in (1,2) else 0,S-h if j>=2 else 0,w,h))
 sides=[]
 for s in range(4):
  a=cs[s][3+s%2];b=cs[(s+1)%4][3+s%2];sides.append([(m,positions(w,s,a)) for m,w in words(S-a-b)])
 count=0; bad=0
 # Check line constraints independently by interval endpoints, not cells or bitset recurrence.
 def rec(s,mask,rects):
  global count,bad
  if s==4:
   if mask!=1023:return
   count+=1
   for axis in (0,1):
    for v in sorted({0}|{p[2-axis] for p in rects}|{p[2-axis]+p[4-axis] for p in rects}):
     if v==S:continue
     occ=sorted((p[1+axis],p[1+axis]+p[3+axis]) for p in rects if p[2-axis]<=v<p[2-axis]+p[4-axis])
     start=0
     for a,b in occ+[(S,S)]:
      assert a>=start
      if a-start not in reach:bad+=1;return
      start=b
   return
  for m,p in sides[s]:
   if mask&m or any(collide(a,b) for a in p for b in rects):continue
   rec(s+1,mask|m,rects+p)
 rec(0,0,cs)
 cnt.append({'orientation':r,'frames':count,'linebad':bad});print(cnt[-1],flush=True)
# Positive control from independent solver output.
lines=open('control.log').read().splitlines();p=[tuple(map(int,l.split())) for l in lines[1:-1]];cells=Counter((x+i,y+j) for n,x,y,w,h in p for i in range(w) for j in range(h));assert len(cells)==256 and set(cells.values())=={1} and all(0<=x<16 and 0<=y<16 for x,y in cells)
print('TOTAL',sum(x['frames'] for x in cnt),sum(x['linebad'] for x in cnt));json.dump(cnt,open(f'independent-counts-{order}.json','w'),indent=2)
