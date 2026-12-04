"""Kummer-map independence for the third inputs of both previously rich Vieta curves."""
from pathlib import Path
from math import prod,isqrt
from fractions import Fraction as F
import json,sympy as S
def one(a,b,c,x,half):
    C=a*b*c;B=a*b+a*c+b*c;e=[-(C//v)for v in (a,b,c)]
    def ordinate(X):
        n=prod(X-y for y in e);v=isqrt(n);assert n==v*v
        return v
    def double(X,Y):
        slope=F(3*X*X+2*B*X+(a+b+c)*C,2*Y);z=slope*slope-B-2*X
        return z,slope*(X-z)-Y
    def delta(X):
        return [X-u if X!=u else prod(u-y for y in e if y!=u) for u in e[:2]]
    def parity(T):
        return sorted((j,int(p))for j,v in enumerate(T)for p,i in S.factorint(v).items()if i%2)
    H=0
    if half:
        sq=list(map(isqrt,[-z for z in e]));assert all(z*z==-r for z,r in zip(sq,e))
        H=sum(sq[i]*sq[j] for i,j in [(0,1),(0,2),(1,2)])
        dh=double(H,ordinate(H));assert dh[0]==0 and abs(dh[1])==C
    pts=[e[0],e[1],H,C*x];rows=[parity(delta(X))for X in pts]
    piv={}
    for row in rows:
        v=set(row)
        while v and min(v) in piv:v^=piv[min(v)]
        assert v;piv[min(v)]=v
    # Largest root is the only relevant rational two-torsion for halving; one
    # of its two differences has a nonsquare positive value.
    d=e[2]-e[1];assert d>0 and isqrt(d)**2!=d
    q=F(0);y=F(C);z,w=double(q,y)
    K=(a+b+c)**2-4*B;assert z/C==F(K,4*C)
    # The line through P0 and regular point has equation y=c*x+1; its third
    # intersection is the root x=-1/c. The group sum of the three is zero.
    reg=b-3;assert (c*reg+1)**2==prod(v*reg+1 for v in (a,b,c))
    return {'abc':[a,b,c],'extra':x,'monic_roots':e,'monic_X_for_two_torsion_then_free_candidates':pts,'monic_positive_Y_for_last_two':list(map(ordinate,pts[2:])),'raw_kummer_pairs':[delta(X)for X in pts],'parity_rows':rows,'pivots':sorted(piv),'gf2_rank':len(piv),'halved_origin':half,'nonsquare_largest_root_difference':d}
data=[one(1,36,1225,4,True),one(1,148,21609,13,False)]
Path(__file__).with_name('rank-controls.json').write_text(json.dumps(data,indent=2)+'\n')
