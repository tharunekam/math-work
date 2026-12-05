from collections import deque
from math import gcd
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from probe import CORES, Graph


def classify(width, word):
    g=Graph(width)
    n=g.n
    p=len(word)
    base=np.arange(n, dtype=np.int32)
    nxt=np.empty((n*p,2),dtype=np.int32)
    for i,c in enumerate(word):
        for j,Y in enumerate(g.images[int(c)]): nxt[i*n:(i+1)*n,j]=((i+1)%p)*n+Y
    adj=csr_matrix((np.ones(n*p*2,dtype=bool),(np.repeat(np.arange(n*p),2),nxt.ravel())),shape=(n*p,n*p))
    _,labels=connected_components(adj,directed=True,connection='strong')
    sizes=np.bincount(labels)
    info=[]
    for l in np.flatnonzero(sizes>1):
        nodes=np.flatnonzero(labels==l)
        dist={int(nodes[0]):0}
        q=deque(dist)
        modulus=0
        while q:
            u=q.popleft()
            for v in nxt[u]:
                v=int(v)
                if labels[v]!=l: continue
                if v in dist:
                    modulus=gcd(modulus,abs(dist[u]+1-dist[v]))
                else: dist[v]=dist[u]+1;q.append(v)
        colors={}
        ambiguity=set()
        for u,d in dist.items():
            i,st=divmod(u,n)
            if word[i]!='0': continue
            k=d%modulus
            prev=colors.setdefault(k,(st&1,u))
            if prev[0]!=(st&1): ambiguity.add(i)
        info.append((len(nodes),modulus,sorted(ambiguity)))
    return sorted(info,reverse=True)


if __name__=='__main__':
    import sys
    for k in map(int,sys.argv[1:]):
        for w in ((CORES[1]+'0'*8), ''.join(c+'0'*8 for c in CORES)):
            v=classify(k,w)
            print(k,len(w),len(v),v[:8],flush=True)
