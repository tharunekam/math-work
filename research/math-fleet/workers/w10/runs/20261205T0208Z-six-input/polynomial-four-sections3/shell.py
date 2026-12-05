"""Third signed group shell on both polynomial families, with the W10-owned chart excluded."""
from itertools import product
from fractions import Fraction as Q
from pathlib import Path
import json,sys
import sympy as sp

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'polynomial-four-sections'))
import search as p
F=p.F;t=p.t
def raw_add(P,R,L,A,B):
    if P is None:return R
    if R is None:return P
    x,y=P;u,v=R
    if x!=u:s=(v-y)/(u-x)
    elif y+v==0:return None
    else:s=(3*L*x*x+2*A*x+B)/(2*y)
    z=(s*s-A)/L-x-u
    return z,s*(x-z)-y
def inherited(base):
    r=json.loads((here.parent/'polynomial-four/continuation.json').read_text());K=r['positive_coefficient_shift']
    rn=F.from_expr(sp.sympify(r['numerator']));rd=F.from_expr(sp.sympify(r['denominator']))
    n,d=p.normalized(rn/rd);q,R=p.div(n,d)
    from math import lcm
    m=lcm(*(x.denominator for x in q))
    assert m==1 and all(x.denominator==1 for x in R)
    return (n,d),dict(kind='gap_complete',start=3,bound=K,quotient=[[x.numerator,x.denominator] for x in q],m=m,scaled_remainder=list(map(int,R)),poles=[],integers=r['all_integral_specializations_k_at_least_three'])
def go():
    from collections import Counter
    fs={};counts=Counter();shared,prior=inherited(here)
    with (here/'charts.jsonl').open('w') as out:
        for name in ('sadowski','andrasek'):
            start,b,c,X,Y,L,A,B=p.family(name)
            G=list(zip(X,Y));roots=[-F.one,-1/b,-1/c];f=dict(family=name,start=start,b=p.normalized(b)[0],c=p.normalized(c)[0],roots_known=[p.normalized(x)[0] for x in X],ordinates=[p.normalized(y)[0] for y in Y]);fs[name]=f
            sign=lambda s:1 if s>0 else -1
            for w in product(range(-3,4),repeat=5):
                if sum(map(abs,w))!=3 or next((a for a in w if a),0)<0:continue
                P=None
                for v,(x,y) in zip(w,G):
                    for _ in range(abs(v)):P=raw_add(P,(x,sign(v)*y),L,A,B)
                if P:
                    xx,yy=P
                    assert yy*yy==(1+xx)*(1+b*xx)*(1+c*xx)
                for j in range(4):
                    if name=='andrasek' and w==(0,0,1,-1,-1) and j==0:continue
                    r=dict(word=w,torsion=j,family=name)
                    if j==0:z=P[0] if P else None
                    elif P is None:z=roots[j-1]
                    elif P[0]==roots[j-1]:z=None
                    else:
                        a=roots[j-1];d=(a-roots[j%3])*(a-roots[(j+1)%3]);z=a+d/(P[0]-a)
                    if z is None:r['infinity']=True;cert=dict(kind='infinity')
                    else:
                        n,d=p.normalized(z);r.update(n=n,d=d)
                        if z in X:r['known']=X.index(z)
                        if name=='andrasek' and (n,d)==shared:
                            r['prior_source']='../polynomial-four/continuation.json';cert=prior
                        else:cert=p.classify(f,r,cap=100000)
                    r['certificate']=cert;counts[cert['kind']]+=1;print(json.dumps(r,separators=(',',':')),file=out,flush=True)
    (here/'families.json').write_text(json.dumps(fs,indent=2)+'\n');print(counts,flush=True)
if __name__=='__main__':go()
