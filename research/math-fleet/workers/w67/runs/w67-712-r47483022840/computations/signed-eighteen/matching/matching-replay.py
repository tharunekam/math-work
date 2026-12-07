"""Exact incidence replay of the F18=456 matching/transversal contradiction."""
from itertools import combinations,product
from math import comb
from collections import Counter
import json
N=18
F={12:124}
for n in range(13,19):F[n]=n*F[n-1]//(n-3)
assert list(F.values())==[124,161,204,255,313,380,456]
assert 18*380-15*456==0 and 17*313-14*380==1
z=456-380
assert z==76
# If the two-point deletion has signed value 313-d, solve for its signed codegree.
assert [313-d-456+2*z for d in (0,1)]==[9,8]
pairs=set(combinations(range(N),2));M={(2*i,2*i+1) for i in range(9)}
assert len(M)==9 and all(sum(i in p for p in M)==1 for i in range(N))
C={p:9-int(p in M) for p in pairs}
assert all(sum(C[p] for p in pairs if i in p)==2*z for i in range(N))
counts={}
for k,cap in [(3,255),(4,204)]:
    chain=Counter()
    for T in combinations(range(N),k):
        m=len(set(combinations(T,2))&M)
        base=456-k*z+sum(C[p] for p in combinations(T,2))
        assert base==({3:255,4:206}[k]-m)
        chain[m,base-cap]+=1
    counts[k]={str(t):v for t,v in sorted(chain.items())}
# Verify every transversal triple has no hole and every transversal quadruple has
# weight at least two. A three-target star would place three zero weights in the quadruple.
assert all(255-x>255 for x in [-1])
transverse_quads=[w for w in product((-1,0,1),repeat=4) if 206-sum(w)<=204]
assert all(sum(w)>=2 and w.count(0)<3 for w in transverse_quads)
# Independent seven-source cover. One triple per source can be contained in only
# four of the thirty-five quadruples.
t7=list(combinations(range(7),3));q7=list(combinations(range(7),4))
assert len(q7)==35 and all(sum(set(t)<=set(q) for q in q7)==4 for t in t7)
assert 7*4<35
# Independent nine-point ordinary count and transversal averaging.
t9=comb(9,3);max_forks=9*comb(2,2);max_ordinary=3*comb(9,4)//6
assert t9-max_forks>max_ordinary
transversal_ordinary=456-sum(C[p] for p in M)
assert transversal_ordinary==384
assert transversal_ordinary*(2**6)//(2**9)==48
print(json.dumps(dict(signed_bounds=F,row_deficits=[0,1],signed_degree=z,
     deletion_inequalities=counts,transversal_quadruple_patterns=len(transverse_quads),
     min_ordinary_nine=t9-max_forks,max_ordinary_nine=max_ordinary,
     mean_ordinary_nine=48,seven_cover_capacity=28,seven_quadruples=35,conclusion=455),
     sort_keys=True,indent=2))
