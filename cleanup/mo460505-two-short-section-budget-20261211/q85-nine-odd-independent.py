from itertools import product, combinations, islice
import numpy as np
P=np.array([v for v in product(range(3), repeat=5) if next((x for x in v if x),0)==1],dtype=np.int16)
Z=(P@P.T)%3==0
basis=(P!=0).sum(axis=1)==1
E=Z[~basis]
base=Z[basis].sum(axis=0)%2!=0
# Test every hyperplane, including those having point representatives in the basis.
counts=np.zeros(121,dtype=np.int64)
total=size60=0
it=combinations(range(len(E)),4)
while True:
    a=np.array(list(islice(it,25000)),dtype=np.int16)
    if len(a)==0: break
    total+=len(a)
    S=base^E[a[:,0]]^E[a[:,1]]^E[a[:,2]]^E[a[:,3]]
    S=S[S.sum(axis=1)==60]
    size60+=len(S)
    for i,row in enumerate(Z):
        if not len(S): break
        S=S[(S[:,row].sum(axis=1)%3)==0]
        counts[i]+=len(S)
print('total',total,'size60',size60,'successive mod3 survivors',counts.tolist())
assert total==7160245 and size60==1888680 and counts[-1]==0
