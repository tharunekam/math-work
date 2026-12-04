from math import comb,lcm
from fractions import Fraction as Q
import json
rows=[('4/3',[(19,20)]),('3/2',[(14,15)]),('2',[(9,10)]),('3',[]),('4',[]),('6',[(5,6),(7,9)]),('12',[(7,10)])]
found=[]
for r,ww in rows:
 for n,m in ww:
  assert Q(comb(m,5),comb(n,5))==Q(r)
  A=lcm(*range(n-4,n+1)); B=lcm(*range(m-4,m+1))
  if A==B: found.append([n-4,m-4,A])
found.sort()
assert found==[[1,2,60],[5,6,2520],[10,11,60060],[15,16,232560]]
print(json.dumps(dict(ratios=dict(rows),five_term_equal_lcm_first_terms_and_value=found),indent=2))
