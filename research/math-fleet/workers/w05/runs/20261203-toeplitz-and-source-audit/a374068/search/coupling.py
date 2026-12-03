"""Test a weight-independent productwise injection between derangements."""
from itertools import permutations
from collections import deque
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow
from gap_coefficients import by_diagonal
import numpy as np

def signature(n,order):
    # Signature is the sorted list, with multiplicity, of ranks on a derangement.
    out={}
    for v,m in by_diagonal(n).items():
        k=tuple(sorted(z for j,d in enumerate(v) for z in [order[j]+1]*d))
        out[k]=m
    return out

def inspect(n):
    x=tuple(range(n-1));left=signature(n,x);a=list(left)
    for order in permutations(x):
        right=signature(n,order);b=list(right)
        l,r=len(a),len(b);source=l+r;sink=source+1
        ar=[];ac=[];val=[]
        def add(i,j,d):
            ar.append(i);ac.append(j);val.append(d)
        total=sum(left.values())
        for i,ta in enumerate(a):
            add(source,i,left[ta])
            for j,tb in enumerate(b):
                if all(va<=vb for va,vb in zip(ta,tb)):
                    add(i,l+j,total)
        for j,tb in enumerate(b):add(l+j,sink,right[tb])
        m=coo_matrix((val,(ar,ac)),shape=(sink+1,sink+1),dtype=np.int64).tocsr()
        result=maximum_flow(m,source,sink)
        if result.flow_value<total:
            residual=(m-result.flow).tocsr();seen={source};q=deque([source])
            while q:
                i=q.popleft()
                for j,v in zip(residual.indices[residual.indptr[i]:residual.indptr[i+1]],
                               residual.data[residual.indptr[i]:residual.indptr[i+1]]):
                    if v>0 and j not in seen:
                        seen.add(j);q.append(j)
            witness=[a[i] for i in range(l) if i in seen]
            minimal=[ta for ta in witness if not any(ta!=tb and all(g>=h for g,h in zip(ta,tb)) for tb in witness)]
            print('failure',n,tuple(i+1 for i in order),'coupled',result.flow_value,'total',total,
                  'upward_event_minima',minimal,'base',sum(left[a[i]] for i in range(l)if i in seen),
                  'right',sum(right[b[i]] for i in range(r) if l+i in seen),flush=True)
            return
    print('all coupled',n,flush=True)
if __name__=='__main__':
    for n in range(3,8):inspect(n)
