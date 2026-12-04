"""Exact rational audit of every modular survivor for the known-core extension."""
from fractions import Fraction as F
from functools import cache
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'elliptic'))
from group import plus,neg,fromroots,toroots
from homothetic import iroot
cores=[list(map(int,r.split())) for r in Path(sys.argv[1]).open()]
def mult(P,n):
    if n<0:return mult(neg(P),-n)
    if not n:return None
    H=mult(P,n//2);R=plus(H,H)
    return plus(R,P) if n%2 else R
@cache
def init(a,b,c,d):
    D=b**3-a**3;P=fromroots(F(a),F(b),D);Q=fromroots(F(c),F(d),D)
    for n in range(-8,9):
        if mult(Q,n)==P:return D,P,Q,n
    return D,P,Q,None
stats=Counter()
for s in Path(sys.argv[2]).open():
    row,i,j,n,m=map(int,s.split());x=cores[row];k=3-i-j
    a,c=x[2*i:2*i+2];b,d=x[2*j:2*j+2]
    D,P,Q,relation=init(a,b,c,d)
    R=mult(Q,relation*n+m) if relation is not None else plus(mult(P,n),mult(Q,m))
    Z=toroots(R,D)
    if Z is None:stats['target_identity_or_pole']+=1;continue
    l,h=Z
    if (l,h) in ((a,b),(c,d)):stats['known_column']+=1;continue
    if min(l,h)<=0:stats['nonpositive']+=1;continue
    try:v=iroot(l**3+x[2*k]**3-a**3)
    except AssertionError:stats['third_root_not_positive_cube']+=1;continue
    cand={i:l,j:h,k:v};rs=[x[2*i:2*i+2]+[cand[i]] for i in range(3)]
    if len({r for row in rs for r in row})<9:stats['repeated_entries']+=1;continue
    print('WITNESS',rs);stats['witness']+=1
print(dict(stats))
