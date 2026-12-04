"""All completions of 1,9,10,12, screened in complete Mordell-Weil basis coordinates."""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import sys
import numpy as np
from sympy import primerange, integer_nthroot

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'elliptic'))
from group import plus,neg,toroots
DATA=((37,3,((148,1628),(444,9324)),((1,0),(0,1))),
      (91,2,((156,468),(1092,36036)),((1,-1),(0,1))))

def finite_axis(axis,coeffs,p):
    d,scale,basis,_=axis
    inv=[0]+[pow(i,-1,p) for i in range(1,p)]
    def add(a,b):
        if a is None:return b
        if b is None:return a
        x,y=a;u,w=b
        if x==u:
            if (y+w)%p==0:return None
            t=3*x*x*inv[2*y%p]%p
        else:t=(w-y)*inv[(u-x)%p]%p
        z=(t*t-x-u)%p
        return z,(t*(x-z)-y)%p
    def multiples(P):
        P=tuple(i%p for i in P)
        assert (P[1]**2-P[0]**3+432*d*d)%p==0
        out={0:None}
        h=max(max(map(abs,v)) for v in coeffs)
        for k in range(1,h+1):
            q=add(out[k-1],P);out[k]=q
            out[-k]=None if q is None else (q[0],-q[1]%p)
        return out
    A,B=map(multiples,basis)
    out=np.empty(len(coeffs),dtype=np.int32)
    for idx,(i,j) in enumerate(coeffs):
        q=add(A[i],B[j])
        if q is None or not q[0]:
            out[idx]=p
        else:
            x,y=q
            lower=scale*(y-36*d)*inv[6*x%p]%p
            out[idx]=pow(lower,3,p)
    return out

def exact_pair(axis,coeff):
    d,scale,basis,_=axis
    def mult(P,n):
        if n<0:return mult(neg(P),-n)
        q=None
        while n:
            if n&1:q=plus(q,P)
            P=plus(P,P)
            n>>=1
        return q
    a,b=(tuple(map(F,P)) for P in basis)
    P=plus(mult(a,coeff[0]),mult(b,coeff[1]))
    roots=toroots(P,d)
    if roots is None:return None
    u,v=(scale*q for q in roots)
    assert v**3-u**3==d*scale**3
    return u,v

def evaluate(x,y):
    l,lu=x;g,gu=y
    target=l**3+g**3-1
    if target<=0 or min(l,lu,g,gu)<=0:return 'nonpositive'
    num,a=integer_nthroot(target.numerator,3)
    den,b=integer_nthroot(target.denominator,3)
    if not (a and b):return 'noncube'
    z=F(num,den)
    mat=[[F(1),F(9),l],[F(10),F(12),lu],[g,gu,z]]
    assert all(mat[i][j]**3+1==mat[i][0]**3+mat[0][j]**3 for i in range(3) for j in range(3))
    if len({v for row in mat for v in row})<9:return 'repeated'
    print('WITNESS',mat,flush=True)
    return 'witness'

def scan(h,nprimes):
    coords=[(i,j) for i in range(-h,h+1) for j in range(-h,h+1)]
    eligible=[[c for c in coords if c not in ((0,0),*axis[3])] for axis in DATA]
    for axis,want in zip(DATA,[[(1,10),(9,12)],[(1,9),(10,12)]]):
        assert [exact_pair(axis,c) for c in axis[3]]==want
    specs=[]
    for pp in primerange(97,3000):
        p=int(pp)
        if p%3!=1 or (37*91)%p==0:continue
        left,right=[finite_axis(a,c,p) for a,c in zip(DATA,eligible)]
        z=np.arange(p,dtype=np.int64)
        cubes=np.zeros(p,dtype=bool);cubes[z**3%p]=True
        ok=np.ones((p+1,p+1),dtype=bool)
        ok[:p,:p]=cubes[(z[:,None]+z[None,:]-1)%p]
        specs.append((p,left,right,ok))
        if len(specs)==nprimes:break
    print('primes',*[x[0] for x in specs],flush=True)
    lead=min(8,nprimes)
    masks=[np.packbits(ok[:,right],axis=1,bitorder='little') for _,_,right,ok in specs[:lead]]
    counts={};full=0;coarse=0
    for i in range(len(eligible[0])):
        bits=masks[0][specs[0][1][i]].copy()
        for k in range(1,lead):bits&=masks[k][specs[k][1][i]]
        idx=np.flatnonzero(np.unpackbits(bits,bitorder='little')[:len(eligible[1])])
        coarse+=len(idx)
        for _,left,right,ok in specs[lead:]:
            if not len(idx):break
            idx=idx[ok[left[i],right[idx]]]
        for j in idx:
            a,b=eligible[0][i],eligible[1][int(j)]
            c=evaluate(exact_pair(DATA[0],a),exact_pair(DATA[1],b))
            counts[c]=counts.get(c,0)+1
            print('survivor',a,b,c,flush=True)
            full+=1
    print('radius',h,'points_per_axis_including_controls',len(coords),'complete_four_coordinate_box',len(coords)**2,'universal_degenerate_lines_or_poles',len(coords)**2-len(eligible[0])*len(eligible[1]),'tested',len(eligible[0])*len(eligible[1]),'coarse_survivors',coarse,'full_survivors',full,'exact_results',counts,flush=True)
if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('radius',type=int);ap.add_argument('primes',type=int)
    args=ap.parse_args();scan(args.radius,args.primes)

