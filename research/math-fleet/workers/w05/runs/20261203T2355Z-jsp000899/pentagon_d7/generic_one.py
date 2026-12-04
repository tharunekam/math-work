"""Finite anchors in the generic one-old branch for a 16-point pentagon extension."""
from functools import lru_cache
from itertools import combinations
from collections import Counter
import json
import sympy as sy
from mpmath import iv
from generic_zero import A,old,ki,ivr,gap
v=sy.symbols('v');rt=sy.sqrt(5);T=(rt-1)/2;TI=ki(T);tt=sy.expand
withz=[(sy.S(1),sy.S(0))]
for j in range(4):
    a,b=withz[-1];withz.append((-b,tt(a+T*b)))
TT=[tt(2*a+T*b) for a,b in withz];WS=[(ki(a),ki(b)) for a,b in withz]

def norm(x,y):return x*x+T*x*y+y*y
def nvi(x,y):return x*x+TI*x*y+y*y
def distance(p,q):return nvi(p[0]-q[0],p[1]-q[1])
def plusminus(p,q):return p[0]-q[0],p[1]-q[1]
def rotate(u,p):
    a,b=WS[u];x,y=p;return a*x-b*y,a*y+b*x+TI*b*y

def pin(q):return [distance(q,s) for s in WS]
def orbit(q):
    cc=q[0]+TI*q[1],-q[1]
    return [rotate(k,z) for z in (q,cc) for k in range(5)]

def disjoint(a,b):return a.b<b.a or b.b<a.a

def holds_old(q,c):return not disjoint(distance(q,WS[0]),old[c])
@lru_cache(None)
def para(ci):
    # Project from the old-circle seed point zeta^(ci+1).  The line
    # through it in direction 1+v*zeta has a positive-definite norm.
    u,w=withz[ci+1];den=tt(1+T*v+v*v)
    L=tt(2*(u-1)+T*w+v*(T*(u-1)+2*w))
    return tt(u*den-L),tt(w*den-v*L),den

@lru_cache(None)
def equations(ci):
    X,Y,d=para(ci);N=tt(norm(X,Y));d2=tt(d*d);pinned=[tt(N+d2-d*(TT[j]*X+TT[(j-1)%5]*Y)) for j in range(5)]
    rot=[tt(a*N) for a in A];ref=[]
    for a,b in withz:
        # zeta^k*conj(q) has coordinates a(x+Ty)+b*y and b*x−a*y.
        dx=tt(X-a*(X+T*Y)-b*Y);dy=tt(Y-b*X+a*Y)
        ref.append(tt(norm(dx,dy)))
    rhs=[tt(a*d2) for a in A]+pinned
    return tuple(tuple(tt(left-right) for right in rhs) for left in rot+ref)
@lru_cache(None)
def isol(P):
    phi=sy.Poly(P,v,domain=sy.QQ).sqf_part().monic()
    return tuple((lo,hi) for ((lo,hi),_) in phi.intervals(eps=sy.Rational(1,10**30)))
@lru_cache(None)
def coeffs(poly):return tuple(ki(t) for t in sy.Poly(poly,v).all_coeffs())
def ev(poly,z):
    x=iv.mpf(0)
    for a in coeffs(poly):x=x*z+a
    return x

def points():
    for ci in (0,1):
        u,w=withz[ci+1];qq=(ki(u),ki(-w-T*(u-1)))
        yield ('vertical',ci),qq
        X,Y,den=para(ci);eq=equations(ci)
        for h,row in enumerate(eq):
            for j,phys in enumerate(row):
                assert phys!=0,(ci,h,j)
                if not phys.has(v):continue
                pp=tt(phys*phys.xreplace({rt:-rt}));assert not pp.has(rt)
                for k,(lo,hi) in enumerate(isol(pp)):
                    z=iv.mpf([ivr(lo).a,ivr(hi).b]);chk=ev(phys,z)
                    if chk.a>0 or chk.b<0:continue
                    d=ev(den,z);assert d.a>0
                    yield ('triangle',ci,h,j,k),(ev(X,z)/d,ev(Y,z)/d)
        for sg in (1,-1):
            # If two distinct types have the same old hit c, the two radii
            # come from the unique one-value swap pair.
            RR=(7+sg*rt)/10;real=(1+RR-A[ci])/2;cos=TI/2
            discriminant=tt(RR-real*real);dv=ki(discriminant)
            if dv.b<0:continue
            assert dv.a>0
            y=iv.sqrt(dv/(1-cos*cos))
            yield ('shared_old',ci,sg),(ki(real)-y*cos,y)

def qualifying(q):
    C=pin(q);P=old+C;O=orbit(q)
    for i,j in combinations(range(1,10),2):
        # A valid generic orbit is free; keeping degenerate triangles here is conservative.
        if gap(P+[distance(O[0],O[i]),distance(O[0],O[j]),distance(O[i],O[j])])<=7:return True
    return False

def run():
    count=Counter();rows=[]
    for key,q in points():
        count['generated_branches']+=1
        if key[0]!='shared_old' and not qualifying(q):
            count['no_compatible_triple']+=1;continue
        count['remaining']+=1
        rows.append({'key':key,'q_mid':[float(z.mid) for z in q]})
    return {'counts':dict(count),'pending':rows}
if __name__=='__main__':print(json.dumps(run(),indent=2))
