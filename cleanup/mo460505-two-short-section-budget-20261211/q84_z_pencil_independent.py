# Independent vectorized parity census using a slice-first decomposition.
import itertools
from collections import Counter
import numpy as np
V=np.array([v for v in itertools.product(range(3),repeat=5) if next((a for a in v if a),0)==1],dtype=np.int16)
assert V.shape==(121,5)
z=np.array([1,0,0,0,0]); H=V[:,0]==0
M=(V@V.T)%3==0
for rank in (3,4):
    rays=[(1,0,0,0),(0,1,0,0), (1,1,0,0) if rank==3 else (0,0,1,0)]
    # Test proportionality of the four-coordinate tail, independent of enumeration order.
    S=np.array([any(tuple(v[1:])==r or tuple(v[1:])==tuple(2*x%3 for x in r) for r in rays) for v in V])
    assert S.sum()==9
    base=np.logical_xor.reduce(M[S],axis=0)
    ids=np.flatnonzero(~S & np.any(V!=z,axis=1)); assert len(ids)==111
    hist=Counter(); total=0
    for i,j in itertools.combinations(range(len(ids)-2),2):
        tails=np.array(list(itertools.combinations(ids[j+1:],2)),dtype=np.int16)
        if not len(tails): continue
        total+=len(tails)
        b=base ^ M[ids[i]] ^ M[ids[j]]
        f=b ^ M[tails[:,0]] ^ M[tails[:,1]]
        f=f[f.sum(axis=1)==56]
        hist.update(f[:,H].sum(axis=1).tolist())
    assert total==5989005 and hist[29]==hist[31]==0
    print(rank,total,sum(hist.values()),sorted(hist.items()))
