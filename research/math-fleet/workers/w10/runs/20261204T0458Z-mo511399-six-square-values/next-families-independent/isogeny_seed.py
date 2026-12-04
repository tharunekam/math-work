"""Confirm two rational two-isogeny target models and their initial marked images."""
from pathlib import Path
from fractions import Fraction as F
from math import isqrt,prod
import json
D=Path(__file__).resolve().parent
def run(abc,points):
    a,b,c=abc;C=a*b*c;roots=sorted([-a*b,-a*c,-b*c]);e=roots[-1]
    s=[e-t for t in roots[:-1]];sq=list(map(isqrt,s));assert all(r*r==x for r,x in zip(sq,s))
    A=sum(s);B=prod(s);d=isqrt(B);assert d*d==B
    target=[0,A-2*d,A+2*d];marks=[]
    for x in [0,*points]:
        w=prod(a*x+1 for a in abc);y=isqrt(w);assert y*y==w
        X=F(C*x);Y=F(C*y);u=X-e
        Xp=u+A+B/u;Yp=Y*(1-B/(u*u))
        assert Xp==(Y/u)**2 and Yp*Yp==prod(Xp-r for r in target)
        marks.append({'source_x':x,'image_x':str(Xp),'image_y':str(Yp)})
    return {'source':abc,'source_largest_branch':e,'square_roots_of_branch_differences':sq,
            'target_roots':target,'images':marks,'distinct_initial_images':len({m['image_x']for m in marks})}
p=D/'isogeny-seeds.json';p.write_text(json.dumps([run((1,280,1121),[3,6,4488]),run((3,10,253),[2,8,3194])],indent=2)+'\n')
