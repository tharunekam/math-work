from itertools import combinations
from collections import Counter
# F27 polynomial basis 1,a,a^2, a^3=a+1.
V=[tuple((i//3**j)%3 for j in range(3)) for i in range(27)]
def enc(x):return sum((v%3)*3**i for i,v in enumerate(x))
def plus(x,y):return enc([a+b for a,b in zip(V[x],V[y])])
def minus(x):return enc([-a for a in V[x]])
def square(x):
 a,b,c=V[x];return enc([a*a+2*b*c,2*a*b+2*b*c+c*c,b*b+2*a*c+c*c])
# Compare formula to direct polynomial reduction for every x.
for x in range(27):
 p=[0]*5
 for i,a in enumerate(V[x]):
  for j,b in enumerate(V[x]):p[i+j]+=a*b
 for i in (4,3):p[i-3]+=p[i];p[i-2]+=p[i]
 assert square(x)==enc(p[:3])
F0={minus(square(x)) for x in range(9)}
F1={minus(square(x)) for x in range(9,18)}
assert len(F0)==5 and len(F1)==9
pairbad=F0|{minus(x) for x in F0}
def good(S):
 return all(plus(x,minus(y)) not in pairbad for x,y in combinations(S,2)) and all(plus(plus(x,y),z) not in F0 for x,y,z in combinations(S,3))
# Translation preserves within-fiber constraints since characteristic is three.
anch={k:[(0,)+s for s in combinations(range(1,27),k-1) if good((0,)+s)] for k in range(1,6)}
print('F0',sorted(F0),'F1',sorted(F1))
print('anchored',[(k,len(a)) for k,a in anch.items()])
assert not anch[5]
# Three fiber labels can be independently shifted to anchor A and B,
# with the third shifted by the negative sum of those shifts. This preserves cross sums.
for ka,kb,kc in [(4,4,2),(4,3,3)]:
 counts=Counter();failures=[]
 for A in anch[ka]:
  for B in anch[kb]:
   forbidden={plus(f,minus(plus(a,b))) for f in F1 for a in A for b in B}
   C=sorted(set(range(27))-forbidden)
   counts[len(C)]+=1
   if any(good(s) for s in combinations(C,kc)):failures.append((A,B,C))
 print('cross',ka,kb,kc,'pairs',len(anch[ka])*len(anch[kb]),'available histogram',dict(sorted(counts.items())),'compatible triples',len(failures))
 assert not failures
# The argument above excludes every independent set of size >=10, because each of three fibers has at most 4.
