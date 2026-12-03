from threshold import *
from functools import lru_cache
@lru_cache(None)
def rhs(n,m):
 levels=[];degrees=[]
 for j,k in enumerate(m):
  if j==0 or k:levels.append(1);degrees.append(k)
  else:levels[-1]+=1
 r=evaluate_h2(levels,degrees)
 return Fraction(r['rhs_common_scaled_coefficient'],(1<<n)*r['common_denominator'])
def quot(n,j,m):
 a=list(m);a[j+1]+=2
 v=2*(m[j+1]+2)*rhs(n,tuple(a))
 for k in (j,j+2):
  if k>=n:continue
  a=list(m);a[j+1]+=1;a[k]+=1
  v-=(m[k]+1)*rhs(n,tuple(a))
 return v
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
  for j in range(n-1):
   res=[(q,m) for m in enum(n,2*n-4) if (q:=quot(n,j,m))>0]
   print(n,j,len(res),max(res,default=None),flush=True)
