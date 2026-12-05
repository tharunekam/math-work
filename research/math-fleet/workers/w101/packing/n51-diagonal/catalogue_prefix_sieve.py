"""Return the side tuples still geometrically open under complete catalogue bounds."""
from math import isqrt
from functools import lru_cache
def limits(n,small,lo,bound):
 full=(1<<n)-1;t=n*(n+1)*(n+2)//3
 def tuples(val,g,low=16):
  if g==0:
   if not val:yield ()
   return
  for a in range(low,isqrt(val//g)+1,2):
   for b in tuples(val-a*a,g-1,a):yield (a,)+b
 @lru_cache(None)
 def classify(mask,sides):
  if mask.bit_count()<7*len(sides):return False
  if len(sides)==1:
   s=sides[0]
   if s<=40:return mask in small[s]
   if mask.bit_count()<=bound:return mask in lo[s]
   return True
  lim=mask.bit_count()//len(sides)
  alts=[[(s,m) for m in small[s] if m&mask==m] for s in set(sides) if s<=40]
  if lim<=bound:alts.append([(s,m) for s in set(sides) for m in lo[s] if m.bit_count()<=lim and m&mask==m])
  if not alts:return True
  for s,m in min(alts,key=len):
   remain=list(sides);remain.remove(s)
   if classify(mask^m,tuple(remain)):return True
  return False
 seen=[]
 for g in range(2,n//7+1):
  z=[(ss,classify(full,ss)) for ss in tuples(t,g)];seen.extend(z)
 return dict(n=n,cardinality=bound,total=len(seen),surviving=[ss for ss,possible in seen if possible],by_g={g:[sum(1 for ss,b in seen if len(ss)==g),sum(1 for ss,b in seen if len(ss)==g and b)] for g in range(2,n//7+1)})
