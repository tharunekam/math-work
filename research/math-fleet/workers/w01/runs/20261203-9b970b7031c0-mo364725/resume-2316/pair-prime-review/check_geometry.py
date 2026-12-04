"""Finite regression tests of orientation, cone generation and the full-cycle projector."""
from collections import Counter
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import numpy as np

def facets(s):
    return [(s[:i]+s[i+1:], (-1)**i) for i in range(len(s))]

def signed_boundary(verts,k):
    faces=list(combinations(verts,k))
    cols=list(combinations(verts,k+1))
    pos={r:i for i,r in enumerate(faces)}
    b=np.zeros((len(faces),len(cols)),dtype=np.int64)
    for j,col in enumerate(cols):
        for row,sign in facets(col):
            b[pos[row],j]=sign
    return faces,cols,b

apex_rows=0
norms=Counter()
projectors=[]
cone_identities=0
for m in range(4,9):
    verts=range(m)
    triangles,tets,b3=signed_boundary(verts,3)
    _,_,b2=signed_boundary(verts,2)
    _,fours,b4=signed_boundary(verts,4)
    tetpos={s:i for i,s in enumerate(tets)}
    _,fives,b5=signed_boundary(verts,5)
    assert np.all(b3@b4==0)
    z=b3@b3.T
    assert np.all(z@z==m*z) and np.all(b2@z==0) and np.all(z@b3==m*b3)
    assert np.all(np.diag(z)==m-3) and int(np.trace(z))==m*comb(m-1,3)
    projectors.append({'m':m,'triangles':len(triangles),'cycle_rank':comb(m-1,3),'diagonal_numerator':m-3,'denominator':m})
    assert np.all(b4@b5==0)
    for j,F in enumerate(fives):
        # Every omitted facet has coefficient +1 or -1 in this relation, so this is a
        # simultaneous test for every possible apex, independent of any coloring.
        for omit,sgn in facets(F):
            k=fours.index(omit)
            assert np.array_equal(sgn*b4[:,k],-(b4@b5[:,j]-sgn*b4[:,k]))
            cone_identities+=1
    if m>7:continue
    for sigma_idx,sigma in enumerate(fours):
        slots=list(facets(sigma))
        for bits in product((0,1),repeat=5):
            c={t:bit for (t,_),bit in zip(slots,bits)}
            red=np.array([c.get(t,0) for t in tets],dtype=np.int64)
            col=b3@(red*b4[:,sigma_idx])
            norm=int(col@col)
            assert norm==sum(bits)*(5-sum(bits))
            norms[norm]+=1
            for i,v in enumerate(sigma):
                t=sigma[:i]+sigma[i+1:]
                for row,R in enumerate(triangles):
                    if v in R:continue
                    cone=tuple(sorted((v,*R)))
                    rhs=(c[t]-c.get(cone,0))*int(b3[row,tetpos[t]])
                    assert int(col[row])==(-1)**i*rhs
                    apex_rows+=1
p=Path(__file__).resolve().parent
(p/'geometry-check.json').write_text(json.dumps({'apex_slice_scalar_tests':apex_rows,'interface_norm_counts':dict(norms),'oriented_cone_generation_checks':cone_identities,'projector_checks':projectors,'arithmetic':'All tested integer entries/products below int64 range.'},indent=2)+'\n')
print(apex_rows,cone_identities,projectors)
