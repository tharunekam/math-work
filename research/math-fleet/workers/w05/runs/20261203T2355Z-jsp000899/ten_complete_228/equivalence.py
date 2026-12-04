"""Exact vertex/color canonicalization and a separate invariant for inequivalence."""
from collections import defaultdict
from functools import cache
from itertools import combinations,permutations,product
import collections,hashlib

def fromkey(key,n):
    A=[[-1]*n for _ in range(n)]
    for (i,j),c in zip(combinations(range(n),2),key):A[i][j]=A[j][i]=c
    return tuple(tuple(a) for a in A)

@cache
def canon(M):
    n=len(M);colors=sorted({M[i][j] for i,j in combinations(range(n),2)});deg={c:tuple(sum(j!=i and a==c for j,a in enumerate(row)) for i,row in enumerate(M)) for c in colors};groups=defaultdict(list)
    for c in colors:groups[tuple(sorted(deg[c]))].append(c)
    sig=sorted(groups);best=None;maps=[]
    for p in product(*(permutations(groups[g]) for g in sig)):
        order=tuple(z for q in p for z in q);lut={c:j for j,c in enumerate(order)}
        A=tuple(tuple(lut.get(c,-1) if i!=j else -1 for j,c in enumerate(row)) for i,row in enumerate(M));ds=[tuple(deg[c][i] for c in order) for i in range(n)]
        def rec(P,U):
            nonlocal best,maps
            if not U:
                k=tuple(A[i][j] for i,j in combinations(P,2))
                if best is None or k<best:best=k;maps=[(P,order)]
                elif k==best:maps.append((P,order))
                return
            f={i:(ds[i],tuple(A[i][q] for q in P)) for i in U};target=min(f.values())
            for i in U:
                if f[i]==target:rec(P+(i,),U-{i})
        rec((),set(range(n)))
    return best,tuple(maps)


def refinement(m):
    n=len(m);adj=collections.defaultdict(set)
    for i in range(n):adj[('v',i)]
    for i in range(n):
        for j in range(i):
            e=('e',i,j);c=('c',m[i][j])
            for v in [('v',i),('v',j),c]:adj[e].add(v);adj[v].add(e)
    colors=sorted({m[i][j] for i in range(n) for j in range(i)})
    degrees={c:[sum(m[i][j]==c for j in range(n) if i!=j) for i in range(n)] for c in colors}
    profiles={c:tuple(sorted(degrees[c])) for c in colors}
    labels={v:v[0] for v in adj}
    for c in colors:labels[('c',c)]='c'+repr(profiles[c])
    for i in range(n):labels[('v',i)]='v'+repr(sorted((profiles[c],degrees[c][i]) for c in colors))
    for _ in range(8):
        labels={v:hashlib.sha256((labels[v]+'|'+','.join(sorted(labels[w] for w in ws))).encode()).hexdigest() for v,ws in adj.items()}
    return hashlib.sha256(','.join(sorted(labels.values())).encode()).hexdigest()

