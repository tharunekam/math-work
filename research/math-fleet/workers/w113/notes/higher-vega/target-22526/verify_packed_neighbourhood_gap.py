"""Exact constants and original indices for the disjoint-neighbourhood half bound."""
from fractions import Fraction as F
from itertools import combinations
import json
from higher_critical_owner_patterns import canonical,maximal_independent,price_sets
def verify():
 # On the whole rectangle, h>=1/10 and 2a+q<=a+1/2<=9/10.
 squared=F(3,4)*(F(1,10)/F(9,10))**2
 assert squared==F(1,108) and F(3,20)*F(5,81)==squared
 # h<=1/8 implies z/16>=z^2/2. The $q z/4$ surcharge is at most $z^2/4$.
 assert F(1,16)==F(1,8)/2 and F(1,2)-F(1,4)==F(1,4)
 k={}
 for i in range(3,9):
  g=canonical(i);s=(1<<len(g))-1;owners=maximal_independent(g,s);packed=[]
  for I in owners:
   m,open_=price_sets(g,s,I)
   if open_:continue
   for p in m:
    if min(p.bit_count(),(I^p).bit_count())<2:continue
    assert any(x&y==0 and (x|y)&v==(x|y)for x,y in combinations(m,2)for v in (p,I^p))
   packed.append(I)
  assert len(owners)==9*i+3 and len(packed)==len(owners)-6
  k[i]=dict(total=len(owners),structurally_covered=len(packed),covered_owner_masks=packed)
 return dict(saving_coefficient=str(squared),strip_coefficient='5/81',original_owners=k)
if __name__=='__main__':print(json.dumps(verify(),indent=2))
