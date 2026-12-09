"""Primitive integer rational row reduction."""
from math import gcd

def prim(v):
    d=gcd(*v)
    if not d:
        return tuple(v)
    if next(x for x in v if x)<0:
        d=-d
    return tuple(x//d for x in v)

def rowspace(rows,width):
    mat=[prim(row) for row in rows if any(row)]
    k=0
    for j in range(width):
        p=next((i for i in range(k,len(mat)) if mat[i][j]),None)
        if p is None:
            continue
        mat[k],mat[p]=mat[p],mat[k]
        p=mat[k]
        for i,v in enumerate(mat):
            if i!=k and v[j]:
                mat[i]=prim(tuple(p[j]*x-v[j]*y for x,y in zip(v,p)))
        k+=1
    return tuple(mat[:k])

