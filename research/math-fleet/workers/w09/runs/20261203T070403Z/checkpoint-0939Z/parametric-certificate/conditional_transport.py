"""Test a sequential quantile coupling of the three signature coordinates."""
from grid_certificate import occupancy,diffused
from collections import defaultdict
from itertools import permutations
from fractions import Fraction
import sys
def tree(weights,key):
 if not key:return sum(weights.values())
 d=defaultdict(dict)
 for p,c in weights.items():d[p[key[0]]][p]=c
 return (sum(weights.values()),{x:tree(w,key[1:]) for x,w in d.items()})
def test(n):
 A,_=occupancy(n);B,_=diffused(n)
 for key in permutations(range(3)):
  def rec(A,B,l,prefix):
   if l>=len(key):return
   ma,da=A;mb,db=B;ia=iter(sorted(da));ib=iter(sorted(db));a=next(ia);b=next(ib)
   c=(lambda x:x[0] if isinstance(x,tuple) else x)
   u=c(da[a])*mb;v=c(db[b])*ma
   while True:
    if a<b:return prefix+[(a,b)]
    w=rec(da[a],db[b],l+1,prefix+[(a,b)])
    if w:return w
    used=min(u,v);u-=used;v-=used
    if not u:
     a=next(ia,None)
     if a is None: return
     u=c(da[a])*mb
    if not v:
     b=next(ib,None)
     if b is None:return
     v=c(db[b])*ma
  w=rec(tree(A,key),tree(B,key),0,[])
  print(n,key,w)
for n in map(int,sys.argv[1:]):test(n)
