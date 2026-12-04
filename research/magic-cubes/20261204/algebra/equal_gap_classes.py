"""Find positive rectangles with isomorphic horizontal and vertical Fermat twists."""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
from sympy import integer_nthroot
import numpy as np
from rectangle_collisions import libraries,upper,base

PRIMES=(7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199)
TABLE={}
for p in PRIMES:
    cu=np.zeros(p+1,dtype=bool)
    for i in range(p):cu[pow(i,3,p)]=True
    TABLE[p]=cu

def exact_cube(q):
    n,a=integer_nthroot(q.numerator,3);d,b=integer_nthroot(q.denominator,3)
    return F(n,d) if a and b else None

def candidates(D,L,counts):
    """Necessary modular tests never reject a pole of either coordinate."""
    size=len(L)
    counts['rectangles']+=size*(size-1)//2
    residues=[]
    for p in PRIMES:
        D=F(D)
        if D.numerator%p==0 or D.denominator%p==0:continue
        k=D.denominator*pow(D.numerator%p,-1,p)%p
        x=np.array([p if t.denominator%p==0 else pow(t.numerator%p*pow(t.denominator%p,-1,p)%p,3,p) for t in L],dtype=np.int64)
        residues.append((p,k,x))
    # Bound the temporary arrays for high-rank groups with thousands of points.
    width=max(1,min(size,150000//size))
    for start in range(0,size,width):
        end=min(start+width,size)
        a,b=np.nonzero(np.arange(start,end)[:,None]<np.arange(size)[None,:])
        a+=start
        for p,k,x in residues:
            if not len(a):break
            aa,bb=x[a],x[b]
            good=(aa==p)|(bb==p)|TABLE[p][(k*(bb-aa))%p]
            a,b=a[good],b[good]
        for i,j in zip(a,b):
            counts['residue_survivors']+=1
            x,z=L[int(i)],L[int(j)]
            q=(z**3-x**3)/D
            lam=exact_cube(q)
            if lam is None:continue
            yield x,z,lam

def scan(paths,edges):
    lib=libraries(paths,[])
    counts=Counter();hits=set()
    def check(D,x,y,z,w,lam):
        assert y**3-x**3==w**3-z**3==D
        assert z**3-x**3==lam**3*D
        canon=(1,*sorted((y/x,z/x)),w/x)
        if canon in hits:return
        hits.add(canon)
        print('EQUAL-CLASS',D,lam,canon,flush=True)
    for D,points in lib.items():
        if len(points)<2:continue
        L=sorted(points)
        for x,z,lam in candidates(D,L,counts):
            check(D,x,upper(D,x),z,upper(D,z),lam)
    with open(edges) as data:
        next(data)
        for line in data:
            a,b,c,d,e,f=map(int,line.split())
            y,z,w=F(a,b),F(c,d),F(e,f)
            D=y**3-1
            for x,z,lam in candidates(D,[F(1),z],counts):check(D,x,y,z,w,lam)
    print('counts',dict(counts),'distinct_equal_class_rectangles',len(hits),flush=True)
if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('--groups',nargs='*',default=[]);ap.add_argument('--edges',required=True)
    a=ap.parse_args();scan(a.groups,a.edges)

