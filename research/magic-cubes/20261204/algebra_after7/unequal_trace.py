"""Complete possible third-gap search on each constructed positive 2-trace seed."""
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
from itertools import combinations
import argparse,sys
import numpy as np
from sympy import primerange
ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/'elliptic'))
from group import fromroots,toroots,plus,neg,generate

def cubic(x,p):return ((x*x%p)*x)%p

def mask(p):
    r,s=np.indices((p,p),dtype=np.int64)
    r3=cubic(r,p);s3=cubic(s,p);rs3=cubic(r-s,p)
    ok=r==s
    for b in range(p):
        b3=pow(b,3,p); b6=b3*b3%p;b9=b3*b6%p
        W=3*b*(b6-b3+1)%p; H=(b9+3*b6-6*b3+1)%p;K=(b9-6*b6+3*b3+1)%p
        RA=(r*W-K)%p;SA=(s*W-K)%p
        U=(cubic(RA,p)*(s3-1+b3))%p;V=(-cubic(SA,p)*(r3-1+b3))%p;C=rs3*pow(H,3,p)%p
        z=(C-U-V)%p;F=(cubic(z,p)-27*(C*U%p)*V)%p
        if b3!=1:
            ok|=F==0;continue
        # Evaluate the polynomial after cancelling the universal simple factor b³-1.
        w=(21*pow(b,6,p)-12*pow(b,3,p)+3)%p
        h=(9*pow(b,8,p)+18*pow(b,5,p)-18*b*b)%p
        k=(9*pow(b,8,p)-36*pow(b,5,p)+9*b*b)%p
        up=(3*RA**2%p*(r*w-k)%p*(s3-1+b3)+3*b*b*cubic(RA,p))%p
        vp=(-3*SA**2%p*(s*w-k)%p*(r3-1+b3)-3*b*b*cubic(SA,p))%p
        cp=rs3*(3*H*H*h%p)%p
        vel=(3*z*z%p*(cp-up-vp)-27*(cp*U%p*V+C*up%p*V+C*U%p*vp))%p
        assert not np.any(F)
        ok|=vel==0
    assert np.array_equal(ok,ok.T)
    return ok

def residue(q,p):
    b=q.denominator%p
    return q.numerator%p*pow(b,-1,p)%p if b else None

def accepts(r,s,masks):
    for p,tab in masks:
        a,b=residue(r,p),residue(s,p)
        if a is not None and b is not None and not tab[a,b]:return False
    return True

def cases(d,points):
    singles=[(q,fromroots(*q,d)) for q in points]
    for L,P in singles:
        twice=plus(P,P)
        for R,S in singles:
            if L==R:continue
            other=toroots(plus(twice,neg(S)),d)
            if not other or min(other)<=0:continue
            if other==R or other==L:continue
            if other in points and other<R:continue
            if len(set((*L,*R,*other)))!=6:continue
            for i in (0,1):
                r,s=sorted((R[i]/L[i],other[i]/L[i]))
                yield r,s,i,L,R,other

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--radius',type=int,default=1)
    ap.add_argument('--pmax',type=int,default=151)
    ap.add_argument('--input',default=str(ROOT/'elliptic/rank2000.txt'))
    ap.add_argument('--save',default='unequal_survivors.tsv')
    args=ap.parse_args()
    primes=[int(p) for p in primerange(5,args.pmax+1)]
    masks=sorted([(p,mask(p)) for p in primes],key=lambda pt:pt[1].mean())
    print('sieve primes and accepted fractions',[(p,round(float(t.mean()),4)) for p,t in masks],flush=True)
    stats=Counter();T=Path(args.save).open('w')
    for line in Path(args.input).open():
        d,n,*data=map(int,line.split());base={(Q(data[i],data[i+2]),Q(data[i+1],data[i+2])) for i in range(0,len(data),3)}
        points=base if args.radius==1 else set(generate(list(sorted(base)),d,args.radius))
        stats['fibres']+=1;stats['positive_points']+=len(points)
        for r,s,i,L,R,S in cases(d,points):
            stats['cores']+=1
            if not accepts(r,s,masks):continue
            print(d,r,s,i,*L,*R,*S,file=T,flush=True);stats['remaining']+=1
        if stats['fibres']%1000==0:print(dict(stats),flush=True)
    T.close();print('final',dict(stats),flush=True)

if __name__=='__main__':main()
