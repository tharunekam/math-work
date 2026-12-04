"""All R≠1 finite orbit anchors in the old-zero generic pentagon branch."""
from collections import Counter
from itertools import combinations
import json
from mpmath import iv
import sympy as sy
iv.dps=60
r5=sy.sqrt(5);A=[(5-r5)/2,(5+r5)/2];angles=[(r5-1)/4,(-1-r5)/4]

def ivr(q):q=sy.Rational(q);return iv.mpf(int(q.p))/int(q.q)
def ki(z):
    z=sy.expand(z);a=z.subs(r5,0);b=z.coeff(r5);assert sy.expand(z-a-b*r5)==0;return ivr(a)+ivr(b)*iv.sqrt(5)
def gap(X):
    e=None;m=0
    for x in sorted(X,key=lambda x:x.b):
        if e is None or e<x.a:m+=1;e=x.b
    return m
seed=[(iv.cos(2*iv.pi*j/5),iv.sin(2*iv.pi*j/5)) for j in range(5)]
old=list(map(ki,A));sqdist=lambda p,q:(p[0]-q[0])**2+(p[1]-q[1])**2

def points():
    for i,j in ((0,1),(1,0)):
        R=ki(sy.radsimp(A[i]/A[j]));b=old[1-j]
        u=(1+(1-b)*R)/2;vsq=R-u*u
        if vsq.b<0:continue
        assert vsq.a>0;yield ('old',i,j),R,(u,iv.sqrt(vsq))
    z=sy.symbols('R');a,b=A
    l0=1+z*(1-a);l1=1+z*(1-b)
    for i,c in enumerate(angles,1):
        P=sy.Poly(sy.expand((1-c*c)*l0*l0+(l1-c*l0)**2-4*(1-c*c)*z),z)
        qa,qb,qc=map(ki,P.all_coeffs());disc=qb*qb-4*qa*qc
        if disc.b<0:continue
        assert disc.a>0 and qa.a>0
        rr={sign:(-qb+sign*iv.sqrt(disc))/(2*qa) for sign in (-1,1)}
        for sign,R in rr.items():
            if R.a<=1<=R.b:
                assert sy.expand(P.eval(1))==0 and (rr[-sign].b<1 or rr[-sign].a>1)
                continue # Already covered analytically at R=1.
            if R.b<=0:continue
            x=(1+(1-old[0])*R)/2;co=ki(c);si=iv.sqrt(1-co*co)
            y=(1+(1-old[1])*R-2*x*co)/(2*si)
            yield ('two_cross',i,sign),R,(x,y)

def run():
    cases=[];res=[]
    for typ,R,q in points():
        x,y=q;pinned=[sqdist(q,s) for s in seed]
        # Reflection-transformed orbit sites zeta^j*conj(q).
        refl=[(a*x+b*y,b*x-a*y) for a,b in seed];orb=[R*a for a in old]+[sqdist(q,w) for w in refl]
        n=gap(old+pinned+orb);cases.append({'branch':typ,'R':float(R.mid),'certified_distinct_at_least':n})
        if n<=7:res.append(typ)
    return {'decimal_precision':iv.dps,'finite_branches':cases,'unresolved':res,'R_equals_one':'analytic 15-gon chord palette'}
if __name__=='__main__':print(json.dumps(run(),indent=2))
