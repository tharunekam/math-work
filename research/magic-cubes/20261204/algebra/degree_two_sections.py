"""Branch supports of every triple of constant-curve maps of absolute degree <= 2."""
import sympy as s
from itertools import combinations
from universal_multiples import v,D,val,add
from functools import lru_cache
def support(f):
 a,b=s.fraction(s.factor(f));S=set()
 for h in [a,b]:
  for z,m in s.factor_list(h,v)[1]:
   if m%3:S.add(s.Poly(z,v).monic().as_expr())
 if (s.degree(a,v)-s.degree(b,v))%3:S.add('infinity')
 return frozenset(S)
T=(0,4*D);points={}
for n in (-2,-1,1,2):
 for k,Q in enumerate((None,T,(0,-4*D))):
  if (n,k)==(1,0):continue
  p=add(val(n),Q)
  b=s.factor((p[1]+4*D)/(8*D));assert b not in (0,1,v)
  points[(n,k)]=b
assert len(set(points.values()))==11
scope={j:support(b/v) for j,b in points.items()}
diff={ (i,j):support((points[i]-v)/(points[j]-v)) for i,j in combinations(points,2)}
count={}
for a,b,c in combinations(points,3):
 S=set().union(scope[a],scope[b],scope[c],diff[a,b],diff[a,c])
 num=sum(1 if z=='infinity' else s.degree(z,v) for z in S)
 count[num]=count.get(num,0)+1
 if num<=2:print('RATIONAL-CANDIDATE',a,b,c,S)
print('small sections',len(points),'triples',sum(count.values()),'number of branch values : number of triples',sorted(count.items()))
for j,b in points.items():print(j,b,'admissibility ramification',scope[j])
