import math,itertools,sys,json
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict,Counter
from functools import lru_cache
def primes(n):
 ps=[];p=2
 while p*p<=n:
  if n%p==0:
   ps.append(p)
   while n%p==0:n//=p
  p+=1
 if n>1:ps.append(n)
 return ps
def factors(t,ps):
 ds=[1]
 for p in ps:
  v=0
  while t%p==0:t//=p;v+=1
  if v:ds=[s*p**i for s in ds for i in range(v+1)]
 assert t==1
 return ds
def main(n):
 lines=Path(f'unit-abc-{n}.tsv').read_text().splitlines();ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53][:n]
 coords={(a+b,b) for l in lines for a,b in [tuple(map(int,l.split())),tuple(reversed(tuple(map(int,l.split()))))]}
 pairs=defaultdict(set);by_z={};work=0
 for N,D in coords:
  if N<=2*D:continue
  r=[]
  ds=factors(N*(N-D),ps);limit=(N-1)//D
  if len(ds)<limit:us={(N-e)//D for e in ds if N>e and (N-e)%D==0}
  else:us=range(2,limit+1)
  for u in us:
   if u<2 or u>limit:continue
   e=N-u*D
   work+=1
   if u*(N-D)%e:continue
   v=u*(N-D)//e;h=math.gcd(u-1,v-1);A=(u-1)//h;B=(v-1)//h
   assert v>u and F(N,D)==F(B*(1+A*h),B-A)
   pairs[A,B].add(h);r.append([u,v,h,A,B])
  if r:by_z[N,D]=r
 arr=[[A,B,sorted(hs)] for (A,B),hs in sorted(pairs.items()) if len(hs)>=6]
 pools=Path(f'unit-pair-pools-{n}.json');pools.write_text(json.dumps(arr,separators=(',',':'))+'\n')
 Path(f'unit-pair-origin-{n}.tsv').write_text(''.join(f'{N} {D} {u} {v} {h} {A} {B}\n' for (N,D),rs in sorted(by_z.items()) for u,v,h,A,B in rs))
 print(n,len(coords),work,len(pairs),sum(map(len,pairs.values())),Counter(map(len,pairs.values())),flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
