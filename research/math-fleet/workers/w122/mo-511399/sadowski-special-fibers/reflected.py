"""Independently reduce the reflected model to two square-norm Pell equations."""
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
from sympy import factorint
import json
from integral_classes import necessary
from paired_pell import make_leg
from fast_project import fast_records
from w10_follow import squarefree_choices
r=Path(__file__).resolve().parent
t=9932;b=12*t+7;c=12*t*t+19*t+8
abc=[c-b,c-1,c]
def run():
    ds=[(x*y,x,y) for x in squarefree_choices(factorint(b-1)) for y in squarefree_choices(factorint(b))]
    assert gcd(b,b-1)==1
    history=[[0,len(ds)]]
    for p in sorted({2}|set(factorint(prod(abc)*b*(b-1)))):
        ds=[row for row in ds if necessary(p,abc,row)]
        history.append([p,len(ds)])
    assert ds==[(1,1,1)]
    legs=[]
    for i,j,E,F in [(0,2,94072249401433,79462),(1,2,2367848407,2)]:
        a,aa=abc[i],abc[j];D=a*aa
        ds0=prod(p for p,e in factorint(D).items() if e%2);F*=isqrt(D//ds0)
        assert E*E-ds0*F*F==1
        legs.append(make_leg(a,aa,ds0,E,F))
    (r/'paired-legs-reflected-9932.json').write_text(json.dumps([dict(squarefree=ds[0],legs=legs)],separators=(',',':'))+'\n')
    g=legs[1];k=g['k'];B=10**1000;limit=g['h']*B+g['g'];hits={}
    for U,V in fast_records(g['D'],k,factorint(k),limit):
        x,mod=divmod(U-g['g'],g['h'])
        if mod or x<1:continue
        vv=prod(1+a*x for a in abc);y=isqrt(vv)
        if y*y==vv:hits[x]=y
    assert list(hits)==[16*c-8]
    (r/'pell-projection-reflected-9932-1000.json').write_text(json.dumps(dict(abc=abc,bound=str(B),marks=list(hits.items()),squareclass_sieve=history),indent=2)+'\n')
    print(abc,history,[(l['D'],len(l['seeds'])) for l in legs],hits)
if __name__=='__main__':run()
