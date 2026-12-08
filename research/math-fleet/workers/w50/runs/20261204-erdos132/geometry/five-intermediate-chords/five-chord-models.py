"""One-parameter rational real models for the six five-chord angular terminals."""
from itertools import combinations
from pathlib import Path
import json
from flint import fmpz_poly
P=fmpz_poly
def models():
    src=json.loads(Path(__file__).with_name('cover-5.json').read_bytes())
    return {i:r for i,r in enumerate(src['terminal']) if r['d']==1 and len(r['H'])==5}

def geometry(i):
    m=models()[i];h=m['h'];k=3 if h==3 else 1
    t=P([0,1]);B=1+k*t*t
    ell=max(abs(a) for a,b in m['P'])
    D=B**ell*(2 if h==3 else 1)
    def multiply(z,w):return (z[0]*w[0]-k*z[1]*w[1],z[0]*w[1]+z[1]*w[0])
    vs=[(P([1]),P([]))]
    for _ in range(ell):vs.append(multiply(vs[-1],(1-k*t*t,2*t)))
    pins=[]
    for a,b in m['P']:
        x,y=vs[abs(a)]
        if a<0:y=-y
        if h==3:root=[(2,0),(-1,1),(-1,-1)][b%3]
        elif h==2:root=(1 if b%2==0 else -1,0)
        else:root=(1,0)
        x,y=multiply((x,y),root);s=B**(ell-abs(a))
        pins.append((s*x,s*y))
    norm=lambda x,y:x*x+k*y*y
    assert all(norm(x,y)==D*D for x,y in pins)
    old=[];axes=[]
    for (x,y),(a,b) in combinations(pins,2):
        u,v=a-x,b-y;d=norm(u,v)
        if d not in old:old.append(d)
        dx,dy=k*v,-u
        if not any(dx*b==dy*a for a,b in axes):axes.append((dx,dy))
    assert len(old)==5
    return pins,D,old,k,norm,axes

def guard(i):
    pins,D,old,k,norm,axes=geometry(i)
    p=D
    for a in old:p*=a
    for a,b in combinations(old,2):p*=a-b
    for (x,y),(a,b),(v,w) in combinations(pins,3):p*=(a-x)*(w-y)-(b-y)*(v-x)
    return p//p.gcd(p.derivative())
