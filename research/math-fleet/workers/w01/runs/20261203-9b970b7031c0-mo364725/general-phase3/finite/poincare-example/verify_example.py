"""Independent exact verification of the gain-graph input and a proposed mixed-prime result."""
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import json
import sys

import numpy as np
from sympy import Matrix


def signed_minor(rows, faces):
    pos={row:i for i,row in enumerate(rows)}
    matrix=np.zeros((len(rows),len(faces)),dtype=np.int64)
    for j,f in enumerate(faces):
        for k in range(len(f)):
            t=f[:k]+f[k+1:]
            if t in pos:matrix[pos[t],j]=(-1)**k
    return matrix


def determinant(a):
    assert a.shape[0]==a.shape[1]
    a=a.copy()
    sign=1
    while a.shape[0]>12:
        mask=np.abs(a)==1
        if not np.any(mask) or np.max(np.abs(a))>10**8:
            break
        rr,cc=np.nonzero(mask)
        costs=(np.count_nonzero(a,axis=1)[rr]-1)*(np.count_nonzero(a,axis=0)[cc]-1)
        i,j=rr[int(np.argmin(costs))],cc[int(np.argmin(costs))]
        if i: sign=-sign;a[[0,i]]=a[[i,0]]
        if j: sign=-sign;a[:,[0,j]]=a[:,[j,0]]
        u=int(a[0,0]);sign*=u
        a=a[1:,1:]-a[1:,0,None]*u*a[0,1:]
    return sign*int(Matrix(a.tolist()).det(method='domain-ge'))


def independent_rank(a,p):
    v=np.array(a,dtype=np.int16)%p
    rank=0
    for j in range(v.shape[1]):
        k=next((k for k in range(rank,len(v)) if v[k,j]),None)
        if k is None: continue
        v[[rank,k]]=v[[k,rank]]
        inv=pow(int(v[rank,j]),-1,p)
        for k in np.flatnonzero(v[rank+1:,j])+rank+1:
            v[k,j:]=(v[k,j:]-int(v[k,j])*inv*v[rank,j:])%p
        rank+=1
        if rank==len(v):break
    return rank


def audit(path):
    rec=json.loads(path.read_text())
    m=rec['m'];V=range(m)
    triples=list(combinations(V,3));tetra=list(combinations(V,4))
    tree=[triples[i] for i in rec['initial_integral_two_tree']]
    assert len(set(tree))==len(tree)==comb(m-1,2)
    det2=determinant(signed_minor(list(combinations(range(1,m),2)),tree))
    assert abs(det2)==1
    perm=[p for p in permutations(range(5)) if sum(p[i]>p[j] for i,j in combinations(range(5),2))%2==0]
    inv=lambda p:tuple(p.index(i) for i in range(5))
    mul=lambda p,q:tuple(p[q[i]] for i in range(5))
    identity=tuple(range(5))
    gains=[[perm[x] for x in rr] for rr in rec['edge_gains']]
    assert all(gains[i][i]==identity and all(gains[i][j]==inv(gains[j][i]) for j in V) for i in V)
    products={mul(mul(gains[0][i],gains[i][j]),gains[j][0]) for i,j in combinations(V,2)}
    old=set()
    group={identity}
    while group!=old:
        old=group.copy()
        group|={mul(x,y) for x in old for y in products}
    assert len(group)==60
    present=set(tree);tops=set()
    def facets(t):return {t[:i]+t[i+1:] for i in range(len(t))}
    for j,k in rec['elementary_expansions']:
        t,f=tetra[j],triples[k]
        assert t not in tops and facets(t)-present=={f}
        tops.add(t);present.add(f)
    assert all(mul(gains[i][j],gains[j][k])==gains[i][k] for i,j,k in present)
    missing=sorted(set(triples)-present)
    assert set(missing)=={triples[i] for i in rec['missing']}
    assert all(len(facets(t)-present)!=1 for t in tetra)
    assert all(facets(t)<=present for t in tops)
    mat=signed_minor(missing,tetra)
    result=rec['matroid_intersection']
    det3=None
    if result['cut']:
        cut=result['cut']
        assert sorted(cut['left']+cut['right'])==list(range(len(tetra)))
        r2=independent_rank(mat[:,cut['left']],2);r3=independent_rank(mat[:,cut['right']],3)
        assert [r2,r3]==cut['ranks'] and r2+r3<len(missing)
    else:
        selected=result['basis']
        assert len(set(selected))==len(selected)==len(missing)
        det3=determinant(mat[:,selected])
        assert det3%2 and det3%3
    return {'input':path.name,'m':m,'faces':[m,comb(m,2),len(present),len(tops)],'initial_two_tree_determinant':det2,
            'verified_free_expansions':len(tops),'four_set_free_expansions_remaining':0,
            'finite_quotient_order':len(group),'missing_triangle_count':len(missing),'common_basis_determinant':det3,
            'common_basis_is_integral_completion':None if det3 is None else abs(det3)==1}


if __name__=='__main__':
    print(json.dumps(audit(Path(sys.argv[1])),indent=2))
