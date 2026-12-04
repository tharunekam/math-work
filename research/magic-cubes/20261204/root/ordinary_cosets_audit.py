"""Identify old-image membership directly from rational cube roots, without basis vectors.

The four good-prime projections supplement the eight cubic-descent characters
in the independently verified global rank-eleven saturation certificate. On
the dual-isogeny image the eight descent characters vanish identically. Thus
the remaining four ternary projections distinguish the 81 kernel cosets.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from math import gcd
import json,sys

D=13293998056584952174157235
PRIMES=(11,29,47,101)
def add(P,Q,p):
    if P is None:return Q
    if Q is None:return P
    x,y=P;X,Y=Q
    if x==X and (y+Y)%p==0:return None
    m=(3*x*x*pow(2*y,-1,p) if P==Q else (Y-y)*pow(X-x,-1,p))%p
    z=(m*m-x-X)%p
    return z,(m*(x-z)-y)%p
def times(P,n,p):
    Q=None
    while n:
        if n%2:Q=add(P,Q,p)
        P=add(P,P,p);n//=2
    return Q
def character(a,b,c,e,p):
    if b%p==0 or e%p==0:
        assert (b%p==0)==(e%p==0)
        return 0
    u=a*pow(b,-1,p)%p;v=c*pow(e,-1,p)%p
    W=(4*u*v%p,4*(u**3+v**3)%p)
    assert (W[1]**2-W[0]**3-16*D**2)%p==0
    red=times(W,(p+1)//3,p)
    flex=4*D%p
    return [None,(0,flex),(0,(-flex)%p)].index(red)

path=Path(sys.argv[1]);raw=path.read_bytes();lines=raw.splitlines();count=int(lines[0]);seen=set();cosets=Counter()
for line in lines[1:]:
    a,b,c,e,*coeff,old=map(int,line.split())
    assert len(coeff)==11 and old in (0,1) and min(a,b,c,e)>0
    assert gcd(a,b)==gcd(c,e)==1 and (a,b) not in seen
    seen.add((a,b));assert c**3*b**3-a**3*e**3==D*(b*e)**3
    key=''.join(str(character(a,b,c,e,p)) for p in PRIMES)
    assert (key=='0000')==bool(old)
    cosets[key]+=1
assert sum(cosets.values())==len(seen)==count==19028 and cosets['0000']==234
out={'scope':'All enumerated positive rows checked; four independent ternary reductions directly on dual images, no height extrapolation',
     'source_sha256':sha256(raw).hexdigest(),'script_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
     'primes':PRIMES,'positive_rows':count,'old_image_rows':cosets['0000'],'new_image_rows':count-cosets['0000'],
     'represented_cosets':len(cosets),'histogram':dict(sorted(cosets.items()))}
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='histogram'})
