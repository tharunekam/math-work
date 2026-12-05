#!/usr/bin/env python3
"""Exact over-cover of distance partitions for every real radius ratio r>1.
The base field is Q(t), t=2cos(pi/m), represented by the square-free resultant
of Phi_(2m)(z) and z²-tz+1. All embeddings obey the same exact field identities.
Include generic partition and partitions modulo every irreducible factor of
all pairwise differences of squared-length polynomials. Extra factors with
no positive real root can only over-cover. Exclude factors r, r-1, r+1 or
those that make some squared separation zero, impossible for real r>1.
"""
import sympy as S
from sympy.polys.rings import ring
import argparse, itertools, sys, json
z,t=S.symbols('z t')

def enumerate_models(m,phase):
    cyclo=S.cyclotomic_poly(2*m,z)
    mp=S.Poly(S.resultant(cyclo,z*z-t*z+1,z),t).sqf_part().monic()
    assert mp.is_irreducible
    K=S.QQ.algebraic_field((mp,S.CRootOf(mp,0)))
    R,r=ring('r',K)
    cos=[K.convert(2),K.unit]
    for j in range(2,2*m+1): cos.append(K.unit*cos[-1]-cos[-2])
    assert cos[2*m]==K.convert(2)
    one=R.one
    pts=[(r,2*j) for j in range(m)]+[(one,2*j+phase) for j in range(m)]+[(R.zero,0)]
    n=len(pts); poly=[]; ids={}; base=[[0]*n for _ in pts]
    for i,(a,k) in enumerate(pts):
        for j,(b,l) in enumerate(pts[:i]):
            d=a*a+b*b-a*b*cos[(k-l)%(2*m)]
            assert d
            if d not in ids:ids[d]=len(poly);poly.append(d)
            base[i][j]=base[j][i]=ids[d]+1
    diffs=set(); factors=set(); excluded={r,r-1,r+1}
    for a,b in itertools.combinations(poly,2):
        d=(a-b).monic()
        if d.degree()>0:diffs.add(d)
    for d in diffs:
        # Every polynomial is at most quadratic; verify the exact factorization.
        lc,fac=d.factor_list(); prod=R(lc)
        for q,e in fac:
            prod*=q**e
            factors.add(q.monic())
        assert prod==d
    partitions={tuple(range(1,len(poly)+1)):['generic']}
    skip=0
    for q in sorted(factors,key=str):
        if q in excluded or any(not p.rem(q) for p in poly):skip+=1;continue
        palette={}; pattern=[]
        for p in poly:
            d=p.rem(q)
            if d not in palette:palette[d]=len(palette)+1
            pattern.append(palette[d])
        partitions.setdefault(tuple(pattern),[]).append(str(q))
    print(f'm={m} phase={phase} polynomials={len(poly)} differences={len(diffs)} factors={len(factors)} excluded={skip} partitions={len(partitions)}',file=sys.stderr,flush=True)
    for idx,(p,fs) in enumerate(partitions.items()):
        mat=[[0 if i==j else p[base[i][j]-1] for j in range(n)] for i in range(n)]
        def rot(i):return i if i==2*m else (i//m)*m+(i+1)%m
        assert all(mat[i][j]==mat[rot(i)][rot(j)] for i in range(n) for j in range(n))
        yield idx, mat,max(p),fs

def main():
    a=argparse.ArgumentParser();a.add_argument('--orders',nargs='+',type=int,required=True);a.add_argument('--out',required=True);p=a.parse_args()
    with open(p.out,'w') as f,open(p.out+'.factors.jsonl','w') as meta:
        for m in p.orders:
            for phase in (0,1):
                for i,mat,d,fs in enumerate_models(m,phase):
                    print(m,phase,'partition'+str(i),d,file=f)
                    for row in mat:print(*row,file=f)
                    print(json.dumps({'m':m,'phase':phase,'partition':i,'factors':fs}),file=meta)
                f.flush();meta.flush()
if __name__=='__main__':main()
