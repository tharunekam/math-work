from math import gcd
from itertools import product
from collections import defaultdict
from functools import reduce
import json
P=9457357
ps=[7,13,103,1009]
A=[(0,283,-2924),(0,-2924,-3207),(0,3207,283),(0,-3207,-283),(0,2924,3207),(15,-2924,283),(3,-2697,-3349),(12,-3349,-2697)]
B=[(1,1051,3463),(1,3463,2412),(1,-2412,1051),(1,2412,-1051),(1,-3463,-2412),(14,3463,1051),(4,2076,3533),(11,3533,2076)]
def sq(a,b):
    x=a[1]-b[1];y=a[2]-b[2]
    return ((2*x-y)**2+3*y*y)//4
assert len({(x,y) for _,x,y in A+B})==16
C=defaultdict(list)
for a in A+B:C[a[0]].append(a)
D={t:max(sq(a,b) for a,b in product(v,v)) for t,v in C.items()}
groups=defaultdict(set)
all_labels=set()
for a,b in product(A,B):
    d=a[0]^b[0];L=sq(a,b)
    assert L>0
    assert gcd(P,L)==reduce(lambda x,y:x*y,[p for j,p in enumerate(ps) if not (d>>j)&1],1)
    groups[d].add(L);all_labels.add(L)
assert reduce(gcd,all_labels)==1
assert all(len({sq(a,b) for b in B})==8 for a in A)
assert all(len({sq(a,b) for a in A})==8 for b in B)
for t in C:
    for s in C:
        d=t^s
        if d.bit_count()%2:
            q=reduce(lambda x,y:x*y,[p for j,p in enumerate(ps) if (d>>j)&1],1)
            assert P*q>D[t]
low={d:max(len(C[t]) for t in C if t^d in C) for d in groups}
assert sum(low.values())==32
assert len(all_labels)==33
print(json.dumps(dict(P=P,A=A,B=B,edges=64,K=len(all_labels),fingerprint_counts={d:len(v) for d,v in groups.items()},support_lower=low,aggregated_lower=sum(low.values()),max_pin_palette=8,diam2=D,labels=sorted(all_labels)),indent=2))
