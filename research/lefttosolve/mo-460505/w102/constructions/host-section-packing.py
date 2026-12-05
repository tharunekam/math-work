exec(open('secant.py').read().split('for a,seed in')[0])
from functools import lru_cache
# Affine layer x_4=1; lines have H-short direction.
lines=set()
for x in range(27,54):
 for s in (1,3,9,13):
  lines.add(tuple(sorted((x,add(x,s),add(x,neg[s])))))
assert len(lines)==36

def pack(S):
 short={x if V[x][3]==1 else neg[x] for x in S if V[x][3]}
 masks=[]
 for L in lines:
  m=sum(1<<(x-27) for x in L if x not in short)
  assert m.bit_count()>=2
  masks.append(m)
 incident=[[m for m in masks if m>>i&1] for i in range(27)]
 @lru_cache(None)
 def rec(free):
  if free.bit_count()<2:return 0
  viable=[(i,[m for m in incident[i] if m&free==m]) for i in range(27) if free>>i&1]
  i,opts=min(viable,key=lambda z:len(z[1]))
  if not opts:return rec(free&~(1<<i))
  best=0
  for m in opts:
   best=max(best,1+rec(free^m))
   if best>=free.bit_count()//2:return best
  return max(best,rec(free&~(1<<i)))
 return rec(((1<<27)-1)^sum(1<<(x-27) for x in short))
maxes={};ct=Counter();witnesses={};hist=Counter()
for S in [(1,3,9,13),*gen((1,3,9,13,27))]:
 n=len(S);m=pack(S);ct[n]+=1;hist[n,m]+=1
 if m>maxes.get(n,-1):maxes[n]=m;witnesses[n]=S
print(dict(sorted(ct.items())),dict(sorted(maxes.items())),witnesses,dict(sorted(hist.items())))
