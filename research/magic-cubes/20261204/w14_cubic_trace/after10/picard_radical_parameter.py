"""Compile projective cube-residue masks and test exceptional rational parameters."""
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from struct import pack
import sys
import numpy as np
from sympy import primerange,integer_nthroot
from picard_radical_local import forms,masks
from picard_corner_search import models,add,neg,roots,point
all_forms=forms(); groups=defaultdict(list)
for key,coeff in all_forms:
    if next(v for v in coeff if v)<0:coeff=[-v for v in coeff]
    groups[tuple(coeff)].append(key)
unique=list(groups)
def make():
    ps=list(primerange(7,750));ps=[p for p in ps if p%3==1][:85]
    # One modular mask per residue of the rational parameter, including infinity.
    blocks=(len(unique)+63)//64
    with open('picard_param_masks.bin','wb') as f:
        f.write(pack('=III',len(ps),blocks,len(unique)))
        for p in ps:
            table=np.zeros((p+1,blocks),dtype=np.uint64)
            for i,h in enumerate(unique):
                finite,inf=masks(h,p,p)
                table[np.nonzero(np.append(finite,inf[0]))[0],i//64] |= np.uint64(1<<(i%64))
            f.write(pack('=I',p));f.write(table.tobytes())
    print("unique homogeneous forms up to sign",len(unique),"original",len(all_forms),"primes",len(ps),"blocks",blocks)
def homog(c,a,b):
    n=c[0];z=1
    for w in c[1:]:z*=b;n=n*a+w*z
    return n
def test():
    count=0;cube=0;positive=0;repeated=0;hits=[]
    for line in open('picard_param_survivors.tsv'):
        a,b,k=map(int,line.split());t=F(a,b);co=unique[k];count+=1
        h=homog(co,a,b);_,yes=integer_nthroot(abs(h),3)
        if not yes:continue
        cube+=1;d,A,B=models(t);V=add(A,B);W=add(A,neg(B));ss=[A,B,V,W]
        for key in groups[co]:
            i,j,k,e1,e2,e3,e4,e5=key
            def sgn(P,e):return P if e>0 else neg(P)
            r1=roots(sgn(ss[i-1],e1),d);r2=roots(sgn(ss[j-1],e2),d);r3=roots(sgn(ss[k-1],e3),d)
            if any(not r or min(r)<=0 for r in [r1,r2,r3]):continue
            if len(set(r1+r2+r3))!=6:continue
            g=r2[0]**3-r1[0]**3
            if g==0:continue
            P=point(r1[0],r2[0]);Q=point(r1[1],r2[1]);S=add(sgn(P,e4),sgn(Q,e5));x=roots(S,g)
            if x is None or min(x)<=0:continue
            q=r3[0]**3+x[0]**3-r1[0]**3
            if q<=0:continue
            n,ok=integer_nthroot(q.numerator,3);m,ok2=integer_nthroot(q.denominator,3)
            if not ok or not ok2:continue
            positive+=1;arr=[r1[0],r1[1],x[0],r2[0],r2[1],x[1],r3[0],r3[1],F(n,m)]
            if len(set(arr))==9:hits.append((a,b,key,arr))
            else:repeated+=1
    print("local candidates",count,"exact cube forms",cube,"positive grids at exact parameters",positive,"with repetition",repeated,"nine-distinct",hits)
if __name__=='__main__':
    if sys.argv[1]=='make':make()
    else:test()
