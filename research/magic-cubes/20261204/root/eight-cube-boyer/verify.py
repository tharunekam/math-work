"""Independent exact rational lifting for the Boyer gap sieve.

The complete problem is still open. A surviving full witness, if any, is sent
to the separate exact target verifier; no finite box is a nonexistence proof.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import sys
from sympy import integer_nthroot

sys.set_int_max_str_digits(0)
D, A = 1147627, 240597
BASIS = [(F(320268), F(179670348)), (F(1059348), F(1090069092)),
         (F(13771524), F(51106125564)), (F(2703801,25),F(3297904299,125))]

def add(P,Q):
    if P is None:return Q
    if Q is None:return P
    x,y=P;u,v=Q
    if x==u and y==-v:return None
    s=(3*x*x/(2*y)) if P==Q else (v-y)/(u-x)
    w=s*s-x-u
    return w,s*(x-w)-y

def multiple(P,n):
    if n<0:P=(P[0],-P[1]);n=-n
    Q=None
    while n:
        if n%2:Q=add(Q,P)
        n//=2
        if n:P=add(P,P)
    return Q

def point(c):
    Q=None
    for n,P in zip(c,BASIS):Q=add(Q,multiple(P,n))
    return Q

def cube_root(q):
    a,ok=integer_nthroot(abs(q.numerator),3)
    b,ok2=integer_nthroot(q.denominator,3)
    if not(ok and ok2):return None
    return F(a if q>=0 else -a,b)

def lift(P):
    if P is None or P[0]==0:return None
    X,Y=P
    assert Y*Y==X**3-432*D*D
    lo,hi=(Y-36*D)/(6*X),(Y+36*D)/(6*X)
    assert hi**3-lo**3==D
    first=cube_root(lo**3-A)
    if first is None:return None
    return (first,lo,hi)

def main():
    for P in BASIS:assert P[1]**2==P[0]**3-432*D*D
    p=Path(__file__).parent
    small={}
    for c in product(range(-2,3),repeat=4):
        row=lift(point(c))
        if row is not None:small[c]=row
    filtered={tuple(map(int,line.split())) for line in (p/'search2.tsv').read_text().splitlines()}
    assert set(small)<=filtered
    survivors=[]
    for line in (p/'search60.tsv').read_text().splitlines():
        c=tuple(map(int,line.split()));row=lift(point(c))
        survivors.append({'coefficients':c,'row':None if row is None else list(map(str,row))})
        if row is None:continue
        base=[(F(51),F(72),F(115)),(F(162),F(165),F(178))]
        if min(row)<=0 or len(set(sum((list(r) for r in base+[row]),[])))!=9:continue
        target={'kind':'additive_roots','roots':[list(map(str,r)) for r in base+[row]]}
        (p/'candidate.json').write_text(json.dumps(target,indent=2)+'\n')
        print('FULL CANDIDATE SAVED; requires independent exact verifier and official Lean')
    print(json.dumps({'unfiltered_control_box':2,'unfiltered_control_vectors':625,
                      'exact_cube_rows_in_control':[{ 'coefficients':c,'row':list(map(str,r)) } for c,r in small.items()],
                      'filtered_control_vectors':len(filtered),'box60_exact_survivors':survivors,
                      'full_root_proof':False},indent=2))

if __name__=='__main__':main()
