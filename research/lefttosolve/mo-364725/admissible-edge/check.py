import json
from itertools import combinations

def complex_of(gens):
    return {s for g in gens for k in range(len(g)+1) for s in combinations(g,k)}
def boundary(s):
    return {s[:i]+s[i+1:]: (-1)**i for i in range(len(s))}
def plus(a,b,scale=1):
    out=dict(a)
    for s,c in b.items():
        out[s]=out.get(s,0)+scale*c
        if not out[s]: del out[s]
    return out
def lin(vec,fn):
    out={}
    for s,c in vec.items(): out=plus(out,fn(s),c)
    return out
def project(s):
    if 0 in s and 1 in s: return {}
    return {tuple(0 if x==1 else x for x in s):1}
def h(s):
    if 1 in s and 0 not in s: return {(0,)+s:1}
    return {}
def unit_rank(rows,cols):
    a=[[boundary(s).get(r,0) for s in cols] for r in rows]
    k=0
    while k<min(len(rows),len(cols)):
        pivot=next(((i,j) for i in range(k,len(rows)) for j in range(k,len(cols)) if abs(a[i][j])==1),None)
        if pivot is None: break
        i,j=pivot; a[k],a[i]=a[i],a[k]
        for row in a: row[k],row[j]=row[j],row[k]
        for i in range(k+1,len(rows)):
            c=a[i][k]*a[k][k]
            if c:
                for j in range(k+1,len(cols)): a[i][j]-=c*a[k][j]
                a[i][k]=0
        k+=1
    assert all(a[i][j]==0 for i in range(k,len(rows)) for j in range(k,len(cols)))
    return k
def exact(X,n):
    layers=[sorted(s for s in X if len(s)==k) for k in range(n+2)]
    ranks=[unit_rank(layers[k],layers[k+1]) for k in range(n+1)]
    assert all(r+(ranks[k-1] if k else 0)==len(layers[k]) for k,r in enumerate(ranks))
    assert ranks[-1]==len(layers[-1])
    return {'faces':[len(t) for t in layers],'boundary_ranks':ranks}
def kernel_check(X):
    Q={next(iter(project(s))) for s in X if project(s)}
    assert all(lin(project(s),boundary)==lin(boundary(s),project) for s in X if s)
    both=[s for s in X if 1 in s and 0 not in s and (0,)+s[1:] in X]
    edges=[s for s in X if 0 in s and 1 in s]
    assert {(0,)+s for s in both}==set(edges)
    gens=[{s:1,(0,)+s[1:]:-1} for s in both]+[{s:1} for s in edges]
    for z in gens:
        assert lin(z,project)=={}
        assert all(s in X for s in lin(z,h))
        assert plus(lin(lin(z,h),boundary),lin(lin(z,boundary),h))==z
    return Q,len(gens)
def link(X,v):
    return {tuple(x for x in s if x!=v) for s in X if v in s}
X=complex_of([(0,2,3,4),(0,5,6,7),(1,8,9,10),(1,11,12,13),(0,1)])
Q,kx=kernel_check(X)
W=tuple(x for x in range(14) if x!=1)
Qnew=complex_of([(0,)+s for s in combinations(W[1:],3)])
assert Q<=Qnew
# Complete the split vertex, choosing the original endpoint for every old top face.
Y=set()
for s in Qnew:
    Y.add(s)
    if 0 in s and len(s)<4:
        Y.add((1,)+s[1:]); Y.add((0,1)+s[1:])
    if 0 in s and len(s)==4 and (1,)+s[1:] in X:
        assert s not in X
        Y.remove(s); Y.add((1,)+s[1:])
assert X<=Y and complex_of(Y)==Y and all(s in Y for s in combinations(range(14),3))
Qback,ky=kernel_check(Y); assert Qback==Qnew
print(json.dumps({'old':exact(X,3),'quotient':exact(Q,3),'completed_quotient':exact(Qnew,3),'completed':exact(Y,3),'kernel_contractions':[kx,ky],'endpoint_link_vertices':[len([s for s in link(X,v) if len(s)==1]) for v in (0,1)]},sort_keys=True))
