"""Check both exceptional positive parameters by signed rational rows."""
from itertools import product,combinations
from fractions import Fraction as F
from pure_sextic_search import basis,roots,add,mul
for t in [F(1),F(1,3)]:
 d,P,Q=basis(t)
 G=P if t==1 else Q
 assert (Q if t==1 else P)==mul(2,G)
 values=[]
 for i,j in product(range(-2,3),repeat=2):
  if not(i or j):continue
  z=roots(add(mul(i,P),mul(j,Q)),d)
  if z:values.append(z)
 scales={}
 for (l,u),(h,v) in product(values,repeat=2):
  if min(l,u)<=0 or h*v<=0:continue
  s=l/h
  if len({l,u,s*v})==3:scales.setdefault(s,set()).add((l,u,s*v))
 ans=[(s,a,b) for s,rows in scales.items() for a,b in combinations(rows,2) if len(set(a+b))==6]
 print('t',t,'number of exact pairs of disjoint positive rows at one scale',len(ans))
 assert not ans
