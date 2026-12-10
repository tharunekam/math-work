#!/usr/bin/env python3
"""Exact saturation controls for induced subgraphs of odd-order polarity matrices."""
import json, random
from itertools import combinations
from collections import Counter
import numpy as np

def check_plane(D):
    pts=[(1,x,y) for x in range(D) for y in range(D)]+[(0,1,x) for x in range(D)]+[(0,0,1)]
    B=np.array([[int((u[0]*v[2]+u[2]*v[0]-2*u[1]*v[1])%D==0) for v in pts] for u in pts],dtype=np.int64)
    assert np.array_equal(B@B,D*np.eye(len(B),dtype=np.int64)+1)
    assert np.all(B.sum(1)==D+1)
    absolute=np.diag(B).astype(bool)
    assert int(absolute.sum())==D+1
    assert not np.any((B-np.diag(np.diag(B)))[np.ix_(absolute,absolute)])
    assert np.all((B[:,absolute].sum(1)[~absolute]%2)==0)
    return B,absolute

def audit():
    c=Counter();rng=random.Random(55223);examples={};closest={}
    for D in (3,5,7,11,13,17):
        B,absolute=check_plane(D);n=len(B);a=(D-1)//2;h0=D*a
        def check(S):
            S=np.array(S,dtype=np.int64);old=np.ones(n,dtype=bool);old[S]=False
            C=B[np.ix_(old,old)].copy();np.fill_diagonal(C,0)
            g=C.sum(1);H=g>D;c['deletions']+=1
            assert int(H.sum())<=h0
            if int(H.sum())!=h0:return
            c['saturated']+=1;delta=int(g.sum()-D**3)
            t=C[:,H].sum(1);assert np.all((t==a)|(t==a+1))
            X=B[np.ix_(old,S)];Y=B[np.ix_(S,S)];r=X.sum(0);z=X.sum(1)
            assert np.all((r==D-1)|(r==D));e=int((r==D).sum())
            oldloops=int(absolute[old].sum());newnonloops=int((~absolute[S]).sum())
            assert oldloops>=newnonloops
            assert oldloops+e==1-delta
            assert D+1<=3*newnonloops+e
            assert 3*delta<=2-D-2*e
            assert np.all(z[H]==0) and np.all((z[~H]==1)|(z[~H]==2))
            eta=X[z==1].sum(0);u=Y[:,r==D].sum(1)
            assert np.all(eta+u==1)
            c['partition_checks']+=D+1;c['positive_old_loops']+=oldloops>0;c['positive_new_nonloops']+=newnonloops>0;c['mixed_new_degrees']+=0<e<D+1
            c['tight_three_bound']+=(3*delta==2-D-2*e)
            row=dict(D=D,delta=delta,old_loops=oldloops,new_nonloops=newnonloops,new_degree_D=e,old_degree_histogram=dict(sorted(Counter(map(int,g)).items())))
            if str(D) not in closest or delta>closest[str(D)]['delta']:closest[str(D)]=row
            if oldloops>0 and 'nontrivial' not in examples:examples['nontrivial']=row
        check(np.flatnonzero(absolute))
        # Additional explicit conics xz=lambda*y^2 in the same polarity coordinates.
        for lam in range(1,D):
            check(sorted([x*D+(lam*x*x)%D for x in range(D)]+[n-1]))
        # Exhaust D=3; deterministic samples including perturbations of the deleted conic.
        if D==3:
            for S in combinations(range(n),D+1):check(S)
        else:
            for _ in range(300):check(rng.sample(range(n),D+1))
            absids=list(np.flatnonzero(absolute));nonids=list(np.flatnonzero(~absolute))
            for k in range(1,min(D+1,5)):
                for _ in range(100):check(sorted(set(absids)-set(rng.sample(absids,k))|set(rng.sample(nonids,k))))
    return dict(sorted(c.items()))|dict(closest=closest,examples=examples,passed=True)

if __name__=='__main__':print(json.dumps(audit(),sort_keys=True,indent=2))
