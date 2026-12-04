"""Reduce the two pivot cosets modulo good split primes, retaining affine tables."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
from sympy import primerange,primitive_root
from array import array
import struct,sys
here=Path(__file__).resolve().parent
lines=(here/'weighted_rank4_model.tsv').read_text().splitlines()
d=int(lines[0]);p0,p1,p2,*ks=[tuple(map(F,L.split())) for L in lines[1:]]
R=int(sys.argv[1]); depth=int(sys.argv[2]);which=int(sys.argv[3]);base=p0 if which else None
ids=[t for t in product(range(-R,R+1),range(-R,R+1),range(-R,R+1),range(-depth,depth+1)) if sum(abs(i) for i in t[:3])<=R and (which or any(t))]
prefix=here/f'variable_{which}_{R}_{depth}'
def plus(a,b,p):
    if a is None:return b
    if b is None:return a
    x,y=a;u,v=b
    if x==u and (y+v)%p==0:return None
    m=(3*x*x*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
    z=(m*m-x-u)%p
    return z,(m*(x-z)-y)%p
def red(a,p):
    return None if a is None or a[0].denominator%p==0 else tuple(x.numerator*pow(x.denominator,-1,p)%p for x in a)
def mults(g,lim,p):
    g=red(g,p);v={0:None}
    for i in range(1,lim+1):
        a=plus(v[i-1],g,p);v[i]=a;v[-i]=None if a is None else (a[0],-a[1]%p)
    return v
prefix.with_suffix('.indices').write_text(''.join(' '.join(map(str,t))+'\n' for t in ids))
N=len(ids); npr=48
with prefix.with_suffix('.bin').open('wb') as out:
    out.write(struct.pack('=II',N,npr))
    ct=0
    for pp in primerange(1000000,1100000):
        p=int(pp)
        if p%3!=1 or d%p==0:continue
        mul=[mults(G,R if i<3 else depth,p) for i,G in enumerate(ks)]
        L={};RR={};ys=[]
        for a,b,c,e in ids:
            if (a,b) not in L:L[a,b]=plus(red(base,p),plus(mul[0][a],mul[1][b],p),p)
            if (c,e) not in RR:RR[c,e]=plus(mul[2][c],mul[3][e],p)
            P=plus(L[a,b],RR[c,e],p)
            if P is None:break
            ys.append(P[1])
        if len(ys)!=N:continue
        out.write(struct.pack('=II',p,int(primitive_root(p))))
        array('I',ys).tofile(out);ct+=1
        if ct==npr:break
    assert ct==npr
print('coset',which,'three old kernel directions L1 cap',R,'new direction abs cap',depth,'vertices',N,'whole finite primes',ct,flush=True)
