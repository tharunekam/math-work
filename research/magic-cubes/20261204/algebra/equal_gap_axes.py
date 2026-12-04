"""Complete an equal-gap rectangle from only two positive same-twist axis pairs."""
from argparse import ArgumentParser
from fractions import Fraction as F
from collections import Counter
import numpy as np
import sympy as sy
from equal_gap_classes import PRIMES,TABLE,exact_cube
from rectangle_collisions import libraries,upper

def scan(paths,edges):
    lib=libraries(paths,[])
    with open(edges) as fd:
        next(fd)
        vertices=set()
        for line in fd:
            a,b,c,d,*_=map(int,line.split())
            vertices.update(((a,b),(c,d)))
    for n,d in vertices:
        k=n**3-d**3
        f=sy.factorint(k)
        scale=int(sy.prod(p**(e//3) for p,e in f.items()))
        gap=k//scale**3
        lib.setdefault(gap,set()).add(F(d,scale))
    counts=Counter();seen=set()
    for D,X in lib.items():
        if len(X)<2:continue
        lower=sorted(X)
        L=[upper(D,x)/x for x in lower]
        size=len(L)
        counts['same_twist_axis_pairs']+=size*(size-1)//2
        residues=[]
        for p in PRIMES:
            r=np.array([p if t.denominator%p==0 else pow(t.numerator%p*pow(t.denominator%p,-1,p)%p,3,p) for t in L],dtype=np.int64)
            residues.append((p,r))
        width=max(1,min(size,150000//size))
        for start in range(0,size,width):
            end=min(start+width,size)
            a,b=np.nonzero(np.arange(start,end)[:,None]<np.arange(size)[None,:])
            a+=start
            for p,r in residues:
                if not len(a):break
                aa,bb=r[a],r[b]
                good=(aa==p)|(bb==p)|TABLE[p][(aa+bb-1)%p]
                a,b=a[good],b[good]
            for i,j in zip(a,b):
                counts['residue_survivors']+=1
                u,v=L[int(i)],L[int(j)]
                w=exact_cube(u**3+v**3-1)
                if w is None:continue
                assert (u**3-1)/(v**3-1)==(lower[int(j)]/lower[int(i)])**3
                assert len({F(1),u,v,w})==4
                canon=tuple(sorted((u,v)))+(w,)
                seen.add(canon)
                print('POSITIVE EQUAL-CLASS RECTANGLE',D,canon,flush=True)
    print('counts',dict(counts),'distinct_equal_class_rectangles',len(seen),flush=True)
if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('--groups',nargs='*',default=[]);ap.add_argument('--edges',required=True)
    a=ap.parse_args();scan(a.groups,a.edges)

