#!/usr/bin/env python3
"""Exact candidate partitions for a non-aligned phase with an abundant distance.
For phase not in (pi/m)Z every cross-distance class is a matching. An abundant
class must then occur on both individual rings and across rings. Enumerate its
inner and outer chord indices i<j, fix cross offset zero by reindexing, and
recover phase from the equality. See README for derivation.
"""
import sympy as S
from sympy.polys.rings import ring
import argparse,itertools,json,sys
z,t=S.symbols('z t')

def enumerate_models(m):
    mp=S.Poly(S.resultant(S.cyclotomic_poly(2*m,z),z*z-t*z+1,z),t).sqf_part().monic()
    assert mp.is_irreducible
    K=S.QQ.algebraic_field((mp,S.CRootOf(mp,0)))
    R,B=ring('B',K)
    C=K.unit*K.unit-K.convert(2) # 2cos(2pi/m)
    co=[K.convert(2),C]
    si=[K.zero,K.one]
    for k in range(2,m+1):
        co.append(C*co[-1]-co[-2]);si.append(C*si[-1]-si[-2])
    assert co[m]==K.convert(2) and si[m]==K.zero
    ch=[K.convert(2)-x for x in co] # squared chord lengths at radius 1
    # sin(theta)^2 = 1-(C/2)^2
    s2=K.one-(C/K.convert(2))**2
    n=2*m+1; patterns={}; skipped=0; factor_count=0
    for i,j in itertools.combinations(range(1,m//2+1),2):
        rho=ch[j]/ch[i] # physical rho>1 because 0<i<j<=m/2
        a=rho+K.one-ch[j] # a=2r*cos(phi)
        v=(K.convert(4)*rho-a*a)*s2
        h=B*B-v
        lc,fs=h.factor_list();prod=R(lc)
        for q,e in fs:prod*=q**e
        assert prod==h
        for q,e in fs:
            factor_count+=1
            # all squared-distance classes (same ring, cross, center)
            mats=[[R.zero for _ in range(n)] for _ in range(n)]
            for x in range(n):
                for y in range(x):
                    if x==2*m:d=R(rho if y<m else K.one)
                    elif x<m:d=R(rho*ch[(x-y)%m])
                    elif y>=m:d=R(ch[(x-y)%m])
                    else:
                        k=(x-m-y)%m
                        d=R(rho+K.one-a*co[k]/K.convert(2))+B*si[k]
                    mats[x][y]=mats[y][x]=d.rem(q)
            if any(not mats[x][y] for x in range(n) for y in range(x)):
                skipped+=1;continue
            palette={};p=[]
            for x in range(n):
                for y in range(x):
                    d=mats[x][y]
                    if d not in palette:palette[d]=len(palette)+1
                    p.append(palette[d])
            patterns.setdefault(tuple(p),[]).append({'i':i,'j':j,'factor':str(q)})
    print(f'm={m} factors={factor_count} excluded={skipped} partitions={len(patterns)}',file=sys.stderr,flush=True)
    for idx,(p,fs) in enumerate(patterns.items()):
        mat=[[0]*n for _ in range(n)]; k=0
        for x in range(n):
            for y in range(x):mat[x][y]=mat[y][x]=p[k];k+=1
        def rot(x):return x if x==2*m else (x//m)*m+(x+1)%m
        assert all(mat[x][y]==mat[rot(x)][rot(y)] for x in range(n) for y in range(n))
        yield idx,mat,max(p),fs

def main():
    a=argparse.ArgumentParser();a.add_argument('--orders',nargs='+',type=int,required=True);a.add_argument('--out',required=True);p=a.parse_args()
    with open(p.out,'w') as f,open(p.out+'.factors.jsonl','w') as meta:
        for m in p.orders:
            for i,mat,d,fs in enumerate_models(m):
                print(m,2,'partition'+str(i),d,file=f)
                for row in mat:print(*row,file=f)
                print(json.dumps({'m':m,'phase':'arbitrary','partition':i,'factors':fs}),file=meta)
            f.flush();meta.flush()
if __name__=='__main__':main()
