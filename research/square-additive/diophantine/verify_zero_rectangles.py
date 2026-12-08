"""Verify every marked additive cell, the reciprocal pairs, and the single defective cell."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
import sys

def root(x):
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    assert a*a==x.numerator and b*b==x.denominator
    return F(a,b)

def key(a):return tuple(z/min(a) for z in sorted(a))

def main():
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path('.')
    read=lambda n:json.loads((folder/n).read_bytes())
    seeds=read('complete-zero.seeds.json');idx=read('complete-zero.json')
    assert len(seeds)==len(idx['charts'])==8 and idx['final_classes']==3596 and not idx['witnesses']
    coords=read('zero-corner-charts.json')['charts']+idx['charts'];legs={}
    for g in coords:
        L=list(map(F,g['five_legs']));R=list(map(F,g['four_legs']))
        assert L[0]==R[0]==0 and len(set(L))==5 and len(set(R))==4
        for a in L:
            for b in R:root(a*a+b*b)
        legs[g['id']]=L[1:],R[1:]
    for row,c in zip(seeds,idx['charts'],strict=True):
        marks,rs,_=row;fs=[F(x)**2-rs[0]**2 for x in marks]
        assert len(set(fs))==4
        for off in fs:
            for r in rs:root(off+r*r)
        assert rs==list(map(int,c['five_legs']))
    inverse={}
    for i,(a,b) in legs.items():
        inverse[i]=next(j for j,(l,r) in legs.items() if key(l)==key([1/x for x in a]))
        l,r=legs[inverse[i]]
        k=l[0]*max(a)
        assert sorted(k/x for x in a)==sorted(l) and sorted(k/y for y in b)==sorted(r)
    for m in read('marked-core-50000-check.json')['twenty_four_cells']:
        A=m['rows'];B=m['columns'];floor=m['integer_floor_roots']
        assert len(set(A))==len(set(B))==5 and min(A+B)>=0
        bad=[]
        for i,a in enumerate(A):
            for j,b in enumerate(B):
                assert floor[i][j]==isqrt(a+b)
                if floor[i][j]**2!=a+b:bad.append([i,j])
        assert bad==m['missing']==[[4,4]] and A[4]+B[4]==m['missing_sum']
    print('verified',len(coords),'marked square-legged rectangles and reciprocal map',inverse,'plus all 25 floor roots of the defective square')
if __name__=='__main__':main()
