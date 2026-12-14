from itertools import combinations
from math import gcd
from functools import reduce
A=[(-14,-9),(-10,-17),(11,5),(-9,-12),(5,15),(-10,-16),(7,5),(-15,0),(-17,4),(16,8),(-16,-6),(-5,-1)]
B=[(-14,-14),(10,-5),(-2,16),(25,4),(-2,-12),(-23,-13),(23,15),(-1,-21),(-24,-9),(-4,20),(5,-20),(-8,4)]
ps=[7,31,127]; roots=[(2,4),(5,25),(19,107)]; sets=[({0},{6}),({3,5,16},{1,8,30}),({6,19,24,36,48,59,67,101,103},{33,34,38,39,51,97,104,110,112})]
assert len(set(A+B))==24
assert all(((x+r*y)%p in S)!=((x+s*y)%p in T) for x,y in A+B for p,(r,s),(S,T) in zip(ps,roots,sets))
def d(a,b):
 x,y=a[0]-b[0],a[1]-b[1]
 return ((2*x-y)**2+3*y*y)//4
L={d(a,b) for a in A for b in B}
assert len(L)==85 and reduce(gcd,L)==1
assert max(d(a,(0,0)) for a in A+B)==541
pairs=collisions=0
for pins,targets in [(A,B),(B,A)]:
 for b,c in combinations(targets,2):
  if ((b[0]+2*b[1])%7==0)!=((c[0]+2*c[1])%7==0):
   pairs+=1
   assert all(d(a,b)!=d(a,c) for a in pins)
  collisions+=sum(d(a,b)==d(a,c) for a in pins)
print(dict(palette=len(L),mixed_edges=len(A)*len(B),singleton_mismatch_pairs=pairs,collisions=collisions,radius2=541))
