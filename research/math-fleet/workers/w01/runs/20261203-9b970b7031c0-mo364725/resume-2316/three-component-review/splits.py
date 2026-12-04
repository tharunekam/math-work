"""A small covering family of actual four-column minors for each original-tree split."""
from itertools import permutations,combinations,product
from collections import Counter
import json
import numpy as np
T=((2,0,0),(0,2,0),(0,0,2),(0,1,-2),(0,1,2),(0,2,-1),(0,2,1),
 (1,-1,-1),(1,-1,1),(1,1,-1),(1,1,1),(0,0,3),(0,3,0))
E=((0,1,2),(0,1,-2),(1,0,2),(1,0,-2),(0,2,1),(0,-2,1),(1,2,0),(1,-2,0))
def det_perms(cols):
    total=0
    for p in permutations(range(len(cols))):
        h=1
        for i,k in enumerate(p):
            h*=cols[i][k]*(-1)**sum(l>k for l in p[:i])
        total+=h
    return total
def incidence_check(base,rows):
    minors=list(combinations(range(len(base)),4))
    # Linearity in the new last coordinate. Evaluate on the coordinate unit vectors
    # by the full signed permutation determinant, then use integer matrix multiplication.
    coeff=np.zeros((len(base),len(minors)),dtype=np.int64)
    for j,cols in enumerate(minors):
        for k in cols:coeff[k,j]=det_perms([(*base[i],int(i==k)) for i in cols])
    hits=abs(np.array(rows,dtype=np.int64)@coeff)==1
    assert all(hits.any(axis=1))
    left=np.ones(len(rows),dtype=bool);witness=[]
    while left.any():
        col=int(hits[left].sum(axis=0).argmax())
        witness.append({'columns':minors[col],'new_rows':int((left & hits[:,col]).sum())})
        left &= ~hits[:,col]
    return {'row_count':len(rows),'minimum_unit_minors':int(hits.sum(axis=1).min()),'cover':witness}
def run():
    out={'no_rainbow':incidence_check(E,[(y,-1-w,1,-y-w,h,k,0,0) for y,w,h,k in product(range(2),repeat=4)])}
    obs=[list(range(min(0,z[1]),max(0,z[1])+1)) for z in T]
    obs[-1]=[1,2]
    rows=list(product(*obs));out['initial_rows']=len(rows)
    for g,b,c in [(4,8,9),(3,7,10)]:
        legal=[r for r in rows if -r[b]!=r[c] and r[-1]==r[g]-r[b]+r[c]]
        out['orbit6591_'+str(g)]=incidence_check(T,legal)
    return out
if __name__=='__main__': print(json.dumps(run(),indent=2))
