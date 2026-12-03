"""Fixed-global-subset upper-set test for the finite top-block averaging criterion."""
from functools import lru_cache
from math import comb
import sys
@lru_cache(None)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def grid(n,g,s,d):
 r=2*n-2;q,b=divmod(r-2*s,n)
 us=range(max(0,s-(n-g)),min(g,s)+1);vs=range(max(0,b-(n-g)),min(g,b)+1)
 a=(g-1)**d*g*g;z=g**d
 rows=[]
 for u in us:
  row=[]
  for v in vs:
   L=q*g+2*u+v
   val=a*C(L,d)-z*((g-u)*(g-v)*C(L-q,d)+u*(g-v)*C(L-q-2,d)+(g-u)*v*C(L-q-1,d)+u*v*C(L-q-3,d))
   weight=C(g,u)*C(n-g,s-u)*C(g,v)*C(n-g,b-v)
   row.append(weight*val)
  rows.append(row)
 return rows
def min_upper(rows):
 prev=[0]*(len(rows[0])+1)
 for vals in rows:
  tail=0;best=prev[-1];cur=[best]
  for j in range(len(vals)-1,-1,-1):
   tail+=vals[j];best=min(best,prev[j]);cur.append(best+tail)
  prev=cur[::-1]
 return min(prev)
def scan(n,sset=None,gset=None):
 if sset is None:sset=range(n)
 if gset is None:gset=range(2,n+1)
 bad=[]
 for s in sset:
  for g in gset:
   for d in range(2,2*n-1):
    rows=grid(n,g,s,d)
    val=min_upper(rows)
    if val<0:
     bad.append((s,g,d,sum(map(sum,rows))<0));break
 print(n,len(bad),bad[:24],flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):scan(n)
