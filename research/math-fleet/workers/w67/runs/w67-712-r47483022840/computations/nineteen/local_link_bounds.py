"""Exact link bounds for every induced family on four, five or six vertices."""
import itertools
from functools import lru_cache
import numpy as np

@lru_cache(None)
def link_table(n):
    pairs=list(itertools.combinations(range(n),2)); triples=list(itertools.combinations(range(n),3))
    graphs=np.arange(1<<len(pairs),dtype=np.int64)
    allowed=np.zeros(len(graphs),dtype=np.int64)
    for k,t in enumerate(triples):
        mask=sum(1<<pairs.index(p) for p in itertools.combinations(t,2))
        allowed |= (((graphs&mask)!=mask).astype(np.int64)<<k)
    table=np.zeros(1<<len(triples),dtype=np.int16)
    np.maximum.at(table,allowed,np.asarray([int(g).bit_count() for g in graphs],dtype=np.int16))
    for i in range(len(triples)):
        step=1<<i;matrix=table.reshape(-1,2*step)
        np.maximum(matrix[:,:step],matrix[:,step:],out=matrix[:,:step])
    return table

@lru_cache(None)
def induced_positions(n,k):
    triples={t:i for i,t in enumerate(itertools.combinations(range(n),3))}
    subsets=list(itertools.combinations(range(n),k))
    indices=np.array([[triples[t] for t in itertools.combinations(S,3)] for S in subsets],dtype=np.int16)
    return np.array([sum(1<<i for i in S) for S in subsets]),indices

def tighten(base,n,rhs):
    old=np.asarray([(base>>j)&1 for j in range(n*(n-1)*(n-2)//6)],dtype=np.int64)
    for k in (4,5,6):
        inds,rows=induced_positions(n,k)
        codes=old[rows] @ (1<<np.arange(rows.shape[1],dtype=np.int64))
        rhs[inds]=np.minimum(rhs[inds],link_table(k)[codes])
