"""All possible anchor positions of a five-site D4 orbit in the pure one-old case.
Exact polynomial norms and real-root isolation give outer intervals for y.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from mpmath import iv
import sympy as sy
from zero_one import S,D,sqdist,disjoint
iv.dps=60
t=sy.symbols('t');rt=sy.sqrt(3);aa=(rt-1)/2;rho=2-rt
SS=[(sy.S(1),sy.S(0)),(sy.S(0),sy.S(1)),(-sy.S(1),sy.S(0)),(sy.S(0),-sy.S(1)),(aa,aa),(-aa,aa),(-aa,-aa),(aa,-aa)]
DS=[sy.S(2),sy.S(4),2*rho,4*rho]

def rational_iv(x):
    x=sy.Rational(x);return iv.mpf(int(x.p))/int(x.q)
@lru_cache(None)
def kiv(x):
    x=sy.expand(x);a=x.subs(rt,0);b=x.coeff(rt)
    assert sy.expand(x-a-b*rt)==0
    return rational_iv(a)+rational_iv(b)*iv.sqrt(3)
@lru_cache(None)
def isolate(P):
    P=sy.Poly(P,t,domain=sy.QQ).sqf_part().monic()
    return tuple(qr for qr,_ in P.intervals(eps=sy.Rational(1,10**32)))

def qpoints():
    for si in (0,4):
        sx,syy=SS[si];g=sy.expand(sx*sx+syy*syy)
        for ci,c in enumerate(DS):
            k=c-g
            for typ in ('4R','4y2'):
                for ri in range(12):
                    if ri<4:
                        # RHS is an old squared length.
                        U,V,W=0,0,DS[ri]
                    else:
                        # RHS is R−2p·q+|p|² with R=2s·q+k on the old-hit circle.
                        px,py=SS[ri-4];U,V,W=2*(sx-px),2*(syy-py),k+px*px+py*py
                    if typ=='4R': A,b,d,e=8*sx-U,0,8*syy-V,4*k-W
                    else:A,b,d,e=-U,4,-V,-W
                    A,b,d,e=(sy.expand(v) for v in (A,b,d,e));f=b*t*t+d*t+e
                    if A!=0:phys=(f+A*sx)**2+A*A*((t-syy)**2-c)
                    else:phys=f
                    phys=sy.expand(phys);assert phys!=0,(si,ci,typ,ri)
                    if not phys.has(t):continue
                    pp=sy.expand(phys*phys.xreplace({rt:-rt}));assert not pp.has(rt)
                    for j,(lo,hi) in enumerate(isolate(pp)):
                        y=iv.mpf([rational_iv(lo).a,rational_iv(hi).b]);f0=kiv(b)*y**2+kiv(d)*y+kiv(e)
                        if A!=0:xs=[(0,-f0/kiv(A))]
                        else:
                            if not (f0.a<=0<=f0.b):continue
                            u=kiv(c)-(y-kiv(syy))**2
                            if u.b<0:continue
                            sq=iv.sqrt(u) if u.a>=0 else iv.sqrt(iv.mpf([0,u.b]));xs=[(sg,kiv(sx)+sg*sq) for sg in ((1,) if sq.b==0 else (-1,1))]
                        for sg,x in xs:
                            q=(x,y)
                            if disjoint(sqdist(q,S[si]),D[ci]):continue
                            yield (si,ci,typ,ri,j,sg),q

def spectrum(q):return [sqdist(q,s) for s in S]
def within(q):
    x,y=q;R=x*x+y*y
    return [4*R,2*R,4*x*x,4*y*y,2*(x+y)**2,2*(x-y)**2]
def distinct_lb(vals):
    end=None;n=0
    for v in sorted(vals,key=lambda v:v.b):
        if end is None or end<v.a:n+=1;end=v.b
    return n

def run():
    counts=Counter();rows=[]
    for key,q in qpoints():
        counts['candidate_branches']+=1;pin=spectrum(q);orb=within(q);m=distinct_lb(D+pin+orb)
        if m>=13:counts['at_least_thirteen_lengths']+=1;continue
        counts['remaining']+=1
        x,y=q;rows.append([key,[float(x.mid),float(y.mid)],m])
    return {'counts':dict(counts),'survivors':rows}
if __name__=='__main__':print(json.dumps(run(),indent=2))
