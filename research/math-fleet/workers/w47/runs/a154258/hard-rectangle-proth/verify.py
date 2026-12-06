"""Independent exact verifier: no probable-prime calls, no trusted generator."""
import json,sys
from math import isqrt,prod
from functools import lru_cache
@lru_cache(None)
def f(k):
 if k==0:return 0
 a,b=f(k//2),f(k//2+1) if k//2+1<k else 1
 if k==1:return 1
 c=a*(2*b-a);d=a*a+b*b
 return d if k%2 else c
for r in json.load(open(sys.argv[1])):
 K,e=r['K'],r['parity'];s0,t0=r['s0'],r['t0'];P,n,M,a,b=map(lambda key:int(r[key]),('P','n','M','a','b'));k=r['k'];base=r['base'];rows=r['cover']
 assert k>0 and 0<b<2**k and b%2==1 and P==1+b*2**k and pow(base,(P-1)//2,P)==P-1
 w=f(s0)+f(t0)**2
 assert n==P+w and n>=5 and n%2==e and min(s0,t0)>=2 and max(s0,t0)==K+1 and (f(s0)%2 or f(t0)%2)
 assert len({p for p,_,_ in rows})==len(rows) and M==prod(p for p,_,_ in rows) and 0<=a<M and (n-a)%M==0
 for p,c,h in rows:
  assert p>=3 and p%2 and all(p%d for d in range(2,isqrt(p)+1)) and 0<=c<p and n%p==c and w%p!=c and h>0
 shifts=[];checks=0
 for s in range(2,K+1):
  for t in range(2,K+1):
   x,y=f(s),f(t)
   if not(x%2 or y%2):continue
   z=n-x-y*y
   if z%2==0:continue
   shifts.append(x+y*y)
   assert z>1 and any(z%p==0 and 1<p<z for p,_,_ in rows)
   checks+=1
 assert len(set(shifts))==r['shift_count']
 rem=set(shifts)
 for p,c,h in rows:
  old=len(rem);rem={x for x in rem if x%p!=c};assert old-len(rem)==h
 assert not rem
 print(K,e,'least max index',K+1,'ordered rejections',checks,'distinct',len(set(shifts)),'prime bits',P.bit_length(),'cover primes',len(rows),'PASS')
