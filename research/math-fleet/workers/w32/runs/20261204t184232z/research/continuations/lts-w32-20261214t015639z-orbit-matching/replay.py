"""Independent replay of pinned orbit-matching results, using SciPy and integer norms."""
import json, math
from collections import defaultdict
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

CASES = [
    (91,74,25,[5,6,7,9,11,13],[5,6,7,9,11,13]),
    (133,102,43,[2,7,12],[0,1,3,5,9,11,13,15,17,19,21]),
    (217,25,64,[0,3],[0,1,3,5,7,9,11,13,15,17,19,21,23,25,27,29,31,33,35]),
    (247,178,81,[2,3,5,6,8,11,13,14,16,17,19,22,25,27,28,30,33,36,38,39],[12]),
    (1729,1166,549,[4,27,57],[18,19]),
    (2821,893,999,[],[41]),
]

def orbit(z):
    a,b=z
    return [(a,b),(a-b,a),(-b,a-b),(-a,-b),(b-a,-a),(b,b-a)]

def norm(z):
    a,b=z
    return a*a-a*b+b*b

def labels(a,b):
    d=a[:,None,:]-b[None,:,:]
    v=d[:,:,0]**2+3*d[:,:,1]**2
    assert np.all(v%4==0)
    return np.unique(v//4)

def cart(z):
    return (2*z[0]-z[1],z[1])

def digest(L):
    h=14695981039346656037
    for l in L:
        for c in (str(int(l))+'\n').encode():
            h=((h^c)*1099511628211)&((1<<64)-1)
    return f'{h:016x}'

def verify(q,r,cap,flips,flips_disk):
    m=(q-1)//6; R=math.isqrt(4*q)+1
    Z=sorted((norm((a,b)),(a,b)) for a in range(-R,R+1) for b in range(-R,R+1)
             if (a,b)!=(0,0) and 3*norm((a,b))<=4*q and (a,b)==min(orbit((a,b))))
    roots=(r,(-1-r)%q)
    def res(z,t):return (z[0]+t*z[1])%q
    def ids(t):
        groups=sorted({min(res(z,t) for z in orbit((x,0))) for x in range(1,q)})
        assert len(groups)==m
        return {res(z,t):i for i,x in enumerate(groups) for z in orbit((x,0))}
    u,v=map(ids,roots)
    rows=[[] for _ in range(m)]
    for N,z in Z:
        i,j=u.get(res(z,roots[0])),v.get(res(z,roots[1]))
        if i is not None and j is not None:rows[i].append((N,j,z))
    def size(c):
        ij=[(i,j) for i,row in enumerate(rows) for N,j,z in row if N<=c]
        I,J=zip(*ij)
        M=csr_matrix((np.ones(len(I)),(I,J)),shape=(m,m))
        return int(np.sum(maximum_bipartite_matching(M,perm_type='column')>=0))
    assert size(cap)==m and size(cap-1)<m
    # Reconstruct the exact deterministic witness, independently verify optimal cap above.
    match={}
    def visit(i,seen):
        for N,j,z in rows[i]:
            if N>cap:break
            if j in seen:continue
            seen.add(j)
            if j not in match or visit(match[j][0],seen):
                match[j]=(i,z);return True
        return False
    assert all(visit(i,set()) for i in range(m))
    W=sorted(z for i,z in match.values());D=sorted(z for N,z in Z[:m])
    for t in roots:
        assert len({0}|{res(z,t) for w in W for z in orbit(w)})==q
    def palette(W,flips):
        A=[];B=[];X=set(W)
        for i,w in enumerate(W):
            bit=(i%2)^(i in flips)
            for k,z in enumerate(orbit(w)):
                (B if k%2^bit else A).append(cart(z))
        L=labels(np.array(A),np.array(B));assert len(A)==len(B)==3*m and L[0]>0
        forced={t*norm(w) for w in W for t in (1,4)}
        equations=defaultdict(list)
        for i,w in enumerate(W):
            for j in range(i):
                for k,z in enumerate(orbit(W[j])):
                    l=norm((w[0]-z[0],w[1]-z[1]))
                    if l not in forced:equations[l].append((i,j,k%2))
        for l,C in equations.items():
            graph=defaultdict(list)
            for i,j,t in C:graph[i].append((j,t));graph[j].append((i,t))
            colors={};bad=False
            for i in graph:
                if i in colors:continue
                colors[i]=0;stack=[i]
                while stack:
                    u=stack.pop()
                    for v,t in graph[u]:
                        c=colors[u]^t
                        if v not in colors:colors[v]=c;stack.append(v)
                        elif colors[v]!=c:bad=True
            if bad:forced.add(l)
        assert forced<=set(L)
        miss=min(N for N,z in Z if z not in X)
        core={N for N,z in Z if N<miss};assert core<=forced
        return dict(K=len(L),hash=digest(L),unavoidable=len(forced),core=len(core),firstMissingNorm=miss,gcd=int(np.gcd.reduce(L)),edges=len(A)*len(B))
    return dict(q=q,cap=cap,previousMatching=size(cap-1),matched=palette(W,flips),disk=palette(D,flips_disk))

if __name__=='__main__':
    print(json.dumps([verify(*c) for c in CASES],separators=(',',':')))
