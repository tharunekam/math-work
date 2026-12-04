"""Glue a fixed positive taxicab rectangle and each library rectangle at a corner."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from sympy import integer_nthroot
from rectangle_collisions import base,upper,libraries

PRIMES=(7,13,19,31,37,43,61,67,73,79,97,103,109,127)
CUBES={p:{pow(i,3,p) for i in range(p)} for p in PRIMES}

def positive_cube(numer,denom):
    if numer<=0:
        return None
    for p in PRIMES:
        if numer%p not in CUBES[p]:
            return None
    value,valid=integer_nthroot(numer,3)
    return F(int(value),denom) if valid else None

def other_corner(shared,neighbor,axis):
    a,b=axis.as_integer_ratio()
    return positive_cube((shared*a)**3+(neighbor**3-shared**3)*b**3,b)

def add_group(library, s, x, y, z, w):
    assert y**3-x**3==w**3-z**3==s
    library.setdefault(s,set()).update([x,z])

def scan(core,groups,edges):
    a,b,c,d=core
    assert 0<a<b<c<d and a**3+d**3==b**3+c**3
    # For each possible shared corner, specify the two adjacent corners and the opposite one.
    corners=((a,b,c,d),(b,a,d,c),(c,a,d,b),(d,b,c,a))
    contexts=[(s,u,v,w) for s,i,j,w in corners for u,v in ((i,j),(j,i))]
    lib=libraries(groups,[])
    if edges:
        with Path(edges).open() as data:
            next(data)
            for line in data:
                aa,bb,cc,dd,ee,ff=map(int,line.split())
                rr,tt,zz=F(aa,bb),F(cc,dd),F(ee,ff)
                add_group(lib,rr**3-1,F(1),rr,tt,zz)
    stats=Counter()
    controls=set()
    for gap,X in lib.items():
        if len(X)<2:
            continue
        # Library gaps are cubefree integers except for the added graph edges.
        if isinstance(gap,int):
            points=[(x,upper(gap,x)) for x in X]
        else:
            points=[]
            for x in X:
                h=x**3+gap
                i,ok=integer_nthroot(h.numerator,3)
                j,valid=integer_nthroot(h.denominator,3)
                assert ok and valid
                points.append((x,F(i,j)))
        stats['library_rectangles']+=len(points)*(len(points)-1)//2
        for orient in range(2):
            ds=points if orient==0 else [(u,l) for l,u in points]
            for x,y in ds:
                if x<=0 or y<=0:
                    raise RuntimeError('requires positive representation')
                slope=y/x
                aa,bb=slope.as_integer_ratio()
                m,n=aa**3,bb**3
                cm=[(m%p,n%p) for p in PRIMES]
                for s,u,v,w in contexts:
                    stats['fixed_corner_first_tests']+=1
                    if any((s**3*i+(v**3-s**3)*j)%p not in CUBES[p] for p,(i,j) in zip(PRIMES,cm)):
                        continue
                    cx=positive_cube(s**3*m+(v**3-s**3)*n,bb)
                    if cx is None:
                        continue
                    stats['fixed_corner_first_cubes']+=1
                    for z,t in ds:
                        if x==z:
                            continue
                        stats['second_corner_tests']+=1
                        cz=other_corner(s,u,z/x)
                        if cz is None:
                            continue
                        matrix=[[F(w),F(v),cx],[F(u),F(s),s*y/x],[cz,s*z/x,s*t/x]]
                        assert all(matrix[i][j]**3+matrix[1][1]**3==matrix[i][1]**3+matrix[1][j]**3 for i in range(3) for j in range(3))
                        distinct=len({v for row in matrix for v in row})
                        stats['positive_cube_grids_with_'+str(distinct)+'_distinct']+=1
                        if distinct==9:
                            print('WITNESS',matrix,flush=True)
                        elif len(controls)<2:
                            controls.add(str(matrix))
    print('core',core,'counts',dict(stats),'degenerate_positive_controls',*sorted(controls),sep='\n',flush=True)

if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--groups',nargs='*',default=[])
    ap.add_argument('--edges')
    ap.add_argument('--core',nargs=4,type=int,default=[1,9,10,12])
    args=ap.parse_args()
    scan(args.core,args.groups,args.edges)

