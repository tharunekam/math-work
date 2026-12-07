from pathlib import Path
import numpy as np
import physical_lottery as physical
import sys
exact_small=physical.policies

def bank(A,v):
    cap=np.array(v['num'],int)*2
    n=len(cap); d=v['den']
    if np.count_nonzero(cap)<=13:
        return exact_small(A,v)
    rng=np.random.default_rng(921003)
    bundles=[]
    for M in (1800,1800):
        # Price-guided greedy filling, with site prices shared across capacity vertices.
        Z=np.zeros((M,n),np.int16);g=np.zeros((M,n),float)
        rem=np.full(M,d); inds=np.arange(M)
        scale=np.exp(rng.uniform(-4.3,0.8,size=(M,1)))*d
        T=rng.normal(size=(M,n))*scale
        T[:,cap==0]=1e20
        for _ in range(n):
            j=np.argmin(g+T,axis=1)
            delta=np.minimum(cap[j],rem)
            Z[inds,j]+=delta;rem-=delta
            g+=delta[:,None]*A[j]
            T[inds,j]=1e20
            if not rem.any():break
        assert np.all(rem==0)
        bundles.append(Z)
    Z=np.unique(np.concatenate(bundles),axis=0)
    assert np.all(Z.sum(1)==d) and np.all(Z>=0) and np.all(Z<=cap)
    N=Z.astype(float)/(2*d);E=np.sum(N*(N@A),axis=1)*.5
    return Z,N,E

physical.policies=bank
if __name__=='__main__':
    for name in sys.argv[1:]:
        f=Path(name);h=physical.json.loads(f.read_text())
        if f.with_name('proof-{}-{}{}.json'.format(h['i'],h['c'],h['p'])).exists():continue
        physical.solve(f,220)
