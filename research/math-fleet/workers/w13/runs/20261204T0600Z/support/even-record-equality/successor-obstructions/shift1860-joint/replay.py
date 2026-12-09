from math import isqrt
from collections import Counter
from itertools import product
import json
N=lambda p:452*(504*p*p+1)**2+52
A=lambda p:504*p*p-1
B=lambda p:168*p*p+1
forms=lambda p:[p,504*p*p+1,252*p*p+1,336*p*p+1,1008*p*p+1,12*p-1,12*p+1,1008*p*p+11,N(p)-1,N(p)-3,1008*p*p-1,1008*p*p+5,A(p),B(p)]
# finite branch of the cube proof
cube=[]
for d in range(1,505):
 if 504%d==0:
  z=(d-1)**3+1
  if z%504==0 and isqrt(z//504)**2==z//504:cube.append(d)
assert not cube
# all prime-residue checks used for stripping the selected core primes
res={}
for q in [2,3,5,7,11,13,17,19,113]:
 eligible=[p for p in range(1,q) if (q not in [2,3,5,7,11,13] or N(p)%q==0) and (q!=17 or N(p)%q in [13,15])]
 assert all(B(p)%q for p in eligible)
 assert all(A(p)%q for p in eligible) if q not in [5,113] else True
 if q==5:assert all(A(p)%q==0 for p in eligible)
 res[str(q)] = [p for p in eligible if A(p)%q==0]
# for 5^2, compare the three shift roots; each elevated shift has two lifts
five={str(j):[p for p in range(25) if p%5 in [2,3] and (N(p)-j)%25==0] for j in [165,1860,9205]}
assert len(set(sum(five.values(),[])))==6
# local 113 choices and residue check for new forms
for p in [5,38,66,47,8,1]:assert A(p)%113 and B(p)%113
assert A(29)%113==0 and B(29)%113 and all(x%113 for x in forms(29)[:12])
# every selected prime has a root-free value after prescribed contents except
# those already forced in the old construction; 29 is the only extra small prime
assert any(all(x%29 for x in forms(p)) for p in range(29))
# classify joint exponent profiles by flags at 5 and 113
C1=Counter((a>1,c>0) for a in range(1,42) for b in range(1,42) for c in range(42) if 8*(a+1)*(b+1)*(c+2)<=167)
C2=Counter((x>1,z>1) for x in range(1,576) for y in range(1,576//(x+1)+1) for z in range(1,1150//((x+1)*(y+1))) if (x+1)*(y+1)*(z+1)<=1150)
C3=Counter((False,a>0) for a in range(266) for b in range(267//(a+2)) for c in range(267//((a+2)*(b+1))) if (a+2)*(b+1)*(c+1)<=267)
C4=Counter((a>1,c>0) for a in range(1,39) for c in range(37) if (a+1)*(c+2)<=77)
profiles=[(a,c) for a in range(1,39) for c in range(37) if (a+1)*(c+2)<=77]
assert sum(C1.values())==13 and sum(C2.values())==13614 and sum(C3.values())==3858
old=0;new=0
for (f1,w1),(f2,w2),(f3,w3),(f4,w4) in product(*(C.items() for C in [C1,C2,C3,C4])):
 if f1[0]+f2[0]>1 or f1[1]+f2[1]+f3[1]>1:continue
 old+=w1*w2*w3*w4
 if sum(f[0] for f in [f1,f2,f3,f4])<=1 and sum(f[1] for f in [f1,f2,f3,f4])<=1:new+=w1*w2*w3*w4
assert old==87626610*len(profiles)
print(json.dumps(dict(cube_small_hits=cube,core_roots=res,five_lifts=five,profiles=len(profiles),prime_forcing=sum((a+1)*(c+2)>=39 for a,c in profiles),prior_combinations=old,compatible=new,excluded=old-new),sort_keys=True))
