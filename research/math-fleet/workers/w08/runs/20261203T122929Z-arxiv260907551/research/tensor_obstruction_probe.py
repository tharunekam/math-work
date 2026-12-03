"""Exact finite-dimensional diagnostic for the published quartic obstruction.

This is exploratory algebra, not a proof of the rigidity conjecture.
No Lean assertion or external claim is produced.
"""
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
import sympy as s

def probe(d, coeffs, name):
    triples=list(combinations_with_replacement(range(d),3))
    quads=list(combinations_with_replacement(range(d),4))
    idx={(direction,t):direction*len(triples)+j for direction in range(d) for j,t in enumerate(triples)}
    rindex={(a,t):a*len(quads)+j for a in range(d) for j,t in enumerate(quads)}
    mat=s.zeros(d*len(quads),d*len(triples))
    def C(*args): return coeffs.get(tuple(sorted(args)),0)
    # E_a(h)=2 C_aij h_i D_ljpq h_l h_p h_q
    #       +5 D_laij C_lpq h_p h_q h_i h_j
    #       -4 D_laij h_l h_i C_jpq h_p h_q.
    for a,i,j,l,p,q in product(range(d),repeat=6):
        mat[rindex[a,tuple(sorted((i,l,p,q)))],idx[l,tuple(sorted((j,p,q)))]]+=2*C(a,i,j)
        mat[rindex[a,tuple(sorted((p,q,i,j)))],idx[l,tuple(sorted((a,i,j)))]]+=5*C(l,p,q)
        mat[rindex[a,tuple(sorted((l,i,p,q)))],idx[l,tuple(sorted((a,i,j)))]]-=4*C(j,p,q)
    ker=mat.nullspace()
    norm=s.zeros(d,d*len(triples))
    gram=s.zeros(d*len(quads),d*len(triples))
    for a in range(d):
        for i,j,k in product(range(d),repeat=3):
            norm[a,idx[a,tuple(sorted((i,j,k)))]]+=C(i,j,k)
        for t in quads:
            for i,j,k,l in set(__import__('itertools').permutations(t)):
                for v in range(d):
                    gram[rindex[a,t],idx[a,tuple(sorted((v,k,l)))]]+=C(v,i,j)
    norm_fail=[];gram_fail=[]
    for b in ker:
        if norm*b!=s.zeros(d,1):norm_fail.append(list(norm*b))
        if gram*b!=s.zeros(d*len(quads),1):gram_fail.append(list(b))
    return {'d':d,'name':name,'C':{','.join(map(str,k)):v for k,v in coeffs.items()},
        'equations':mat.rows,'unknowns':mat.cols,'nullity':len(ker),
        'norm_derivative_automatically_zero':not norm_fail,
        'quartic_norm_polynomial_derivative_automatically_zero':not gram_fail,
        'counterexample_D':gram_fail[:1],'norm_derivative_examples':norm_fail[:1]}

if __name__=='__main__':
    out=[]
    for d in (2,3,4):
        cases=[('rank_one',{(0,0,0):1}),('diagonal',{(i,i,i):i+1 for i in range(d)}),
          ('trace_axis',{tuple(sorted((i,j,k))):((1 if i==0 and j==k else 0)+(1 if j==0 and i==k else 0)+(1 if k==0 and i==j else 0)) for i,j,k in combinations_with_replacement(range(d),3)}),
          ('planar_exception',{(0,0,0):0,(0,1,1):1})]
        for name,C in cases:
            r=probe(d,C,name);out.append(r);print(json.dumps(r,default=str),flush=True)
    Path('scout-research/next-after-mobius/tensor-obstruction-probe.json').write_text(json.dumps(out,default=str,indent=2)+'\n')
