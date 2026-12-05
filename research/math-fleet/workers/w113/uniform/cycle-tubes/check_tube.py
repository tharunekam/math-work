"""Exact four-vertex tests of interpolation, closed boundary transfer and polarization."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
import json


def mix(t, x, y):
    return tuple((1-t)*xi+t*yi for xi,yi in zip(x,y,strict=True))


def bernstein(t, q):
    return (1-t)**2*q[0]+2*t*(1-t)*q[1]+t**2*q[2]


def energy(edges,x,y):
    return sum((x[a]*y[b]+x[b]*y[a] for a,b in edges),F(0))


def packet(x, y, cover0, cover1):
    assert sum(x)==sum(y)==F(1,2)
    return x,y,tuple(a+b for a,b in zip(x,cover0)),tuple(a+b for a,b in zip(y,cover1))


def main():
    frac=lambda x:tuple(map(F,x))
    inputs=[
        packet(frac(['1/5',0,'3/10',0]),frac([0,'1/5',0,'3/10']),
               frac([0,'2/5',0,'1/10']),frac(['2/5',0,'1/10',0])),
        packet(frac(['1/5',0,'3/10',0]),frac(['1/10','1/5','1/5',0]),
               frac([0,'1/4',0,'1/4']),frac([0,'1/4',0,'1/4']))]
    fixtures=boundary=deficits=directed_terms=0
    n=4;vs=range(n);pairs=list(combinations(vs,2))
    for em in range(1<<len(pairs)):
        es=[pair for j,pair in enumerate(pairs) if em>>j&1]
        for x,y,c,d in inputs:
            q=[energy(es,x,x)/2,energy(es,x,y)/2,energy(es,y,y)/2]
            for t in map(F,['0','1/5','1/2','4/5','1']):
                s=mix(t,x,y);z=mix(t,c,d);p=bernstein(t,q)
                assert sum(s)==F(1,2) and sum(z)==1 and all(0<=a<=b for a,b in zip(s,z))
                assert energy(es,s,s)/2==p
                directed_terms+=1
                r=4*(F(1,50)-p)
                if r<0:continue
                for i,j in permutations(vs,2):
                    for gap in [r/4,r/2]:
                        w=list(z);w[i]-=gap;w[j]+=gap
                        if min(w)<0:continue
                        dist=sum(abs(a-b) for a,b in zip(w,z));assert dist<=r
                        a=tuple(map(min,s,w));loss=F(1,2)-sum(a)
                        k=loss/(F(1,2)+loss)
                        out=tuple(ai+k*(wi-ai) for ai,wi in zip(a,w))
                        assert sum(out)==F(1,2) and all(0<=a<=b for a,b in zip(out,w))
                        assert loss<=dist/2 and energy(es,out,out)<=energy(es,s,s)+loss
                        assert energy(es,out,out)<=F(1,25)
                        fixtures+=1;boundary+=(dist==r);deficits+=(loss>0)
    polys=0
    for a,b in combinations(map(F,['0','1/7','3/5','1']),2):
        for coefficients in product(map(F,['-2','0','5/3']),repeat=3):
            A,B,C=coefficients;value=lambda t:A+B*t+C*t*t
            polar=A+B*(a+b)/2+C*a*b
            for t in [a,(2*a+b)/3,(a+b)/2,b]:
                z=(t-a)/(b-a)
                assert bernstein(z,[value(a),polar,value(b)])==value(t)
                polys+=1
    assert deficits and boundary
    s=Path(__file__).with_name('TubeInterpolation.lean')
    print(json.dumps({'source_sha256':sha256(s.read_bytes()).hexdigest(),
        'simple_graphs':64,'bernstein_equalities':directed_terms,'transfer_fixtures':fixtures,
        'at_closed_radius':boundary,'strict_positive_clipping_loss':deficits,
        'global_subsegment_polynomial_tests':polys,'verified':True},sort_keys=True,indent=2))


if __name__=='__main__':
    main()
