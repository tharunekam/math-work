"""Exact sign separation and positive-support bound on genuine graphs."""
from erdos552_signed_fifth_cap_audit import controls
import json
import numpy as np
import networkx as nx

counts={k:0 for k in ['graphs','rows','negative_nonempty','negative_diagonal','both_signs','positive_support_edges','strict_positivity','positive_support_improvement']}
for g in controls():
    A=nx.to_numpy_array(g,dtype=np.int64); A2=A@A; n=len(A)
    if np.max(A2-np.diag(np.diag(A2)))>1: continue
    deg=A.sum(axis=1); d=int(min(deg)); u=deg-d
    if d<1 or max(u)>1: continue
    F=np.ones((n,n),dtype=np.int64)+(d-1)*np.eye(n,dtype=np.int64)-A2-A
    q=(A*A2).sum(axis=1); h=A@u; s=n-1-d*d
    p=(F==1).sum(axis=1)
    assert np.all(p==s-d*u-h+q)
    assert sum(p)==n*s-(2*d+1)*sum(u)+sum(q)
    counts['graphs']+=1
    total=0
    for v in range(n):
        pos=np.flatnonzero(F[:,v]==1); neg=np.flatnonzero(F[:,v]==-1)
        assert A[np.ix_(pos,neg)].sum()==0
        b=int(A[np.ix_(pos,pos)].sum()); c=int(A[np.ix_(neg,neg)].sum())
        assert c==(1+2*int(u[v]))*int(q[v])
        assert int(F[:,v]@A@F[:,v])==b+c>=0
        total+=b+c
        counts['rows']+=1
        counts['negative_nonempty']+=int(len(neg)>0)
        counts['negative_diagonal']+=int(u[v]==1)
        counts['both_signs']+=int(len(pos)>0 and len(neg)>0)
        counts['positive_support_edges']+=int(b>0)
        counts['positive_support_improvement']+=int(len(neg)>0 and len(pos)>0)
    assert total==int(np.trace(A@F@F))
    counts['strict_positivity']+=int(total>0)
print(json.dumps({'passed':True,'counts':counts},sort_keys=True,indent=2))
