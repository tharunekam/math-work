"""Independent order-13 link obstruction. Branch on which missing pair covers
an old triple. Enumerate bounded 31-pair covers with individual vertex
capacities. This argument uses the established upper ex(13) = 174.
"""
from itertools import combinations
from functools import lru_cache
from collections import Counter
import sys,json
def obstruction(edges,cap=3000000):
 V=range(13); pairs=list(combinations(V,2)); pidx={p:i for i,p in enumerate(pairs)}
 triples=sorted(edges)
 clause=[sum(1<<pidx[p] for p in combinations(t,2)) for t in triples]
 universe=(1<<len(clause))-1
 pair_cover=[sum(1<<j for j,c in enumerate(clause) if c>>i&1) for i in range(len(pairs))]
 star=[sum(1<<i for i,p in enumerate(pairs) if v in p) for v in V]
 limit=[sum(v in t for t in edges)-35 for v in V]  # 12 - (47 - olddeg(v))
 full=(1<<len(pairs))-1
 n=0
 def bits(mask):
  while mask: b=mask&-mask;yield b.bit_length()-1;mask^=b
 def recurse(unhit,allowed,chosen,rem):
  nonlocal n
  n+=1
  if n>cap:raise RuntimeError('node budget')
  for v in V:
   use=(chosen&star[v]).bit_count()
   if use>limit[v]:return False
   if use==limit[v]:allowed &= ~star[v]
  if not unhit:return True
  if rem==0:return False
  best=None; shortest=4
  for j in bits(unhit):
   opts=clause[j]&allowed; k=opts.bit_count()
   if k==0:return False
   if k<shortest:best=opts;shortest=k
  # A sum of largest individual cover sizes overestimates all coverage
  # achievable by rem further pairs, even after overlaps are removed.
  cnt=sorted(((pair_cover[i]&unhit).bit_count() for i in bits(allowed)),reverse=True)
  if sum(cnt[:rem])<unhit.bit_count():return False
  for i in sorted(bits(best),key=lambda i:(unhit&pair_cover[i]).bit_count(),reverse=True):
   allowed^=1<<i
   if recurse(unhit & ~pair_cover[i],allowed,chosen|(1<<i),rem-1):return True
  return False
 return recurse(universe,full,0,31),n
if __name__=='__main__':
 from build_families import cases
 out=[]
 for k,(mask,H) in enumerate(cases()):
  if k>=int(sys.argv[1]):break
  ok,n=obstruction(H,int(sys.argv[2]))
  print(json.dumps([k,mask,ok,n]),flush=True)
