# Full four-mark trace-region optima through p=17

Independent support for W248, separate from active owner files. Parent support checkpoint db5ae1487aeb501c16dcc2b9b6720b27e8bdfdb7. This is a finite exact combinatorial computation, not a Lean verdict or a proof of the unrestricted MO515077.

For prime p, determinant delta != 0, and D contained in F_p, let X be all physical (signed, not projectivized) determinant-delta matrices whose trace belongs to D. The four allowed right marks are I, S=[[0,-1],[1,0]], T=[[1,1],[0,1]], T^-1. Unlike the preceding reserved-upper result, all four marks are available at every source, with no reserved target. We compute the maximum |D| and the maximum physical volume |X| at that cardinality.

For p=7,11,13,17 and both square classes of delta, the exact maximum cardinalities are 3,5,5,7 respectively. At p=17 the maximal physical volumes are 2057 (delta=1) and 2040 (delta=3). The p=7, delta=1 witness D={0,1,2} is an arithmetic progression, so the previous reserved-upper forbidden-pattern criterion is strictly insufficient for the full-mark problem. This is not a contradiction to that criterion, which requires its specified matching strategy.

## Correctness and scope

Replace every source in X by two labeled copies, and give each copy its four actual marked targets among all determinant-delta matrices. A matching saturating these copies is exactly the two-copy certificate. If the union of targets of all source copies has size less than 2|X|, rejection follows from Hall. Otherwise a maximum bipartite matching decides the condition exactly. Enumerate trace sets in decreasing cardinality, checking every set at the first successful cardinality and every larger cardinality. This proves optimal cardinality and physical volume at that cardinality, with no heuristic pruning. Each trace t has p(p+chi(t^2-4delta)) matrices, so its volume is between p(p-1) and p(p+1). All four computed optimal cardinalities are <=(p-1)/2, and therefore any lower-cardinality set has smaller volume. Thus the listed volumes are also global maxima for these four marks at these primes. Scaling matrices by a nonzero scalar bijects determinant square classes and commutes with right marks, so the two representatives exhaust all nonzero determinants. A matching on the complete region restricts to every subset and lifts along reduction modulo a multiple of p because the target mark is invertible. None of this establishes that a general terminal layer is contained in such a region.

Two independent implementations were actually executed: a C++ exhaustive search with an explicit alternating-path matching algorithm, and an independent Python/SciPy sparse maximum matching with literal 2x2 matrix multiplication. The latter replayed all eight complete cases, including all 235956 subsets tested at or above the optimal cardinalities, 189869 rejected by whole-region Hall, 34697 rejected by actual matching, and 11390 feasible sets at the maxima. The eight chosen witnesses have 14598 distinct marked targets in total. The first combined Python run with a 30-second limit completed seven cases before timing out, and the final delta=3 p=17 case was then replayed separately with exit zero. No claim is made beyond p=17.

## C++ results (JSON lines)

```jsonl
{"p":7,"delta":1,"max_cardinality":3,"max_volume_at_max_cardinality":147,"tested":99,"volume_reject":66,"matching_reject":11,"feasible_at_max":22,"witness":[0,1,2]}
{"p":7,"delta":3,"max_cardinality":3,"max_volume_at_max_cardinality":140,"tested":99,"volume_reject":71,"matching_reject":12,"feasible_at_max":16,"witness":[1,2,3]}
{"p":11,"delta":1,"max_cardinality":5,"max_volume_at_max_cardinality":605,"tested":1486,"volume_reject":1203,"matching_reject":231,"feasible_at_max":52,"witness":[1,2,7,8,10]}
{"p":11,"delta":2,"max_cardinality":5,"max_volume_at_max_cardinality":594,"tested":1486,"volume_reject":1235,"matching_reject":193,"feasible_at_max":58,"witness":[1,2,4,5,8]}
{"p":13,"delta":1,"max_cardinality":5,"max_volume_at_max_cardinality":858,"tested":7099,"volume_reject":5099,"matching_reject":1510,"feasible_at_max":490,"witness":[0,1,3,4,7]}
{"p":13,"delta":2,"max_cardinality":5,"max_volume_at_max_cardinality":858,"tested":7099,"volume_reject":5115,"matching_reject":1205,"feasible_at_max":779,"witness":[0,1,2,3,5]}
{"p":17,"delta":1,"max_cardinality":7,"max_volume_at_max_cardinality":2057,"tested":109294,"volume_reject":88672,"matching_reject":16776,"feasible_at_max":3846,"witness":[0,2,3,5,8,10,11]}
{"p":17,"delta":3,"max_cardinality":7,"max_volume_at_max_cardinality":2040,"tested":109294,"volume_reject":88408,"matching_reject":14759,"feasible_at_max":6127,"witness":[0,1,2,3,4,5,8]}
```

Save the preceding block as full_trace.jsonl. The actual executed source and output SHA-256s were:
- C++ source: 1ced49bdb5fc48027769bb25a9655a307973c970085cebaf180004c68299d04f
- JSONL: 02018a406d533e7b4e9d4d9e8eade9f1a9bf970298cc79e8ce45b5646742ad11
- Python verifier: c42d65f8904ad06177a0016974c9e31f435e47370cef10a1e9a86cfa4f81d80c

## Independent reproduction (NumPy and SciPy)

Save the following as verify_full_trace.py and run python verify_full_trace.py full_trace.jsonl 17. The 17 cases may be replayed separately. With limit 13, both p=17 witnesses are checked but their exhaustive replays are skipped.

```python
"""Independent CSR matching and Hall rejection replay (requires NumPy, SciPy)."""
import json,itertools,sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def graph(p,delta):
    matrices=[m for m in itertools.product(range(p),repeat=4) if (m[0]*m[3]-m[1]*m[2])%p==delta]
    ids={m:i for i,m in enumerate(matrices)}
    # Multiplication by literal 2x2 marks, independent of C++ formulas.
    marks=[(1,0,0,1),(0,-1,1,0),(1,1,0,1),(1,-1,0,1)]
    def product(x,y):
        return tuple(sum(x[2*i+k]*y[2*k+j] for k in range(2))%p for i in range(2) for j in range(2))
    E=np.array([[ids[product(x,y)] for y in marks] for x in matrices],dtype=np.int32)
    trace=np.array([(m[0]+m[3])%p for m in matrices]); buckets=[np.flatnonzero(trace==t) for t in range(p)]
    reach=[]
    for b in buckets:
        bits=0
        for x in np.unique(E[b]): bits |= 1<<int(x)
        reach.append(bits)
    return matrices,E,buckets,reach

def verify(rec,full=False):
    p,delta=rec['p'],rec['delta']; matrices,E,buckets,reach=graph(p,delta)
    n=len(matrices)
    def check(D,cert=False):
        src=np.concatenate([buckets[t] for t in D]) if D else np.array([],dtype=np.int32)
        u=0
        for t in D: u |= reach[t]
        if u.bit_count()<2*len(src): return False,0
        e=np.repeat(E[src],2,axis=0).ravel(); L=2*len(src)
        A=csr_matrix((np.ones(len(e),dtype=np.int8),e,np.arange(0,len(e)+1,4,dtype=np.int32)),shape=(L,n))
        mate=maximum_bipartite_matching(A,perm_type='column')
        ok=bool(np.all(mate>=0))
        if ok and cert:
            assert len(set(mate.tolist()))==L
            assert np.all(np.any(np.repeat(E[src],2,axis=0)==mate[:,None],axis=1))
        return ok,1
    D=rec['witness']; assert len(D)==rec['max_cardinality']; assert sum(len(buckets[t]) for t in D)==rec['max_volume_at_max_cardinality']; assert check(D,True)[0]
    if full:
        tested=vol=bad=feasible=0; best=0
        for k in range(p,rec['max_cardinality']-1,-1):
            for D in itertools.combinations(range(p),k):
                tested+=1; ok,used=check(D)
                if not used: vol+=1
                elif not ok: bad+=1
                else:
                    assert k==rec['max_cardinality']; feasible+=1; best=max(best,sum(len(buckets[t]) for t in D))
        assert (tested,vol,bad,feasible,best)==tuple(rec[key] for key in ('tested','volume_reject','matching_reject','feasible_at_max','max_volume_at_max_cardinality'))
    print(json.dumps({'p':p,'delta':delta,'verified_targets':2*rec['max_volume_at_max_cardinality'],'full_independent_replay':full}),flush=True)

if __name__=='__main__':
    limit=int(sys.argv[2]) if len(sys.argv)>2 else 13
    for line in open(sys.argv[1]):
        rec=json.loads(line); verify(rec,rec['p']<=limit)
```
