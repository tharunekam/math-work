"""Generate rational points on the source elliptic curve by an explicit (2,2) residual intersection."""
import json,sys
from collections import Counter
from itertools import product
from fractions import Fraction as Q
from math import prod
import sympy as sp
from parameter_short import p,u,v
from strong import triple,root,ec,mul,value
inf=None
NODES=[(0,-1),(-1,0),(-1,1),(1,-1),(inf,1),(1,inf),(sp.I,sp.I),(-sp.I,-sp.I)]
MON=list(product(range(3),repeat=2))
def row(t,w):
    return [(int(i==2) if t==inf else t**i)*(int(j==2) if w==inf else w**j) for i,j in MON]
def pencil(node):
    eq=[]
    for i,(x,y) in enumerate(NODES):
        if i==node or i==7:continue
        z=row(x,y)
        if i<6:eq.append(z)
        else:eq.extend([[sp.re(z0) for z0 in z],[sp.im(z0) for z0 in z]])
    basis=sp.Matrix(eq).nullspace();assert len(basis)==2
    return tuple(sp.Poly(sum(c*u**i*v**j for c,(i,j) in zip(b,MON)),v,u,domain=sp.QQ).clear_denoms(convert=True)[1].as_expr() for b in basis)
PENS=[pencil(i) for i in range(6)]
def others(t,w):
    for A,B in PENS:
        z=A*B.subs({u:t,v:w})-B*A.subs({u:t,v:w})
        if not z:continue
        res=sp.Poly(sp.resultant(p,z,v),u)
        if not res:continue
        for h in res.ground_roots():
            if h in (0,1,-1):continue
            g=sp.gcd(sp.Poly(p.subs(u,h),v),sp.Poly(z.subs(u,h),v))
            for k in g.ground_roots():
                if k in (0,1,-1) or (t,w)==(h,k):continue
                assert p.subs({u:h,v:k})==0
                yield h,k
def sym(a,b):
    # Only use substitutions that preserve the displayed equation by direct check.
    for x,y in [(a,b),(b,a),(-a,1/b),(1/b,-a),(-b,1/a),(1/a,-b)]:
        if not p.subs({u:x,v:y}):yield x,y
def run(depth,H):
    seed=(sp.Rational(-128,119),sp.Rational(135,169))
    assert not p.subs({u:seed[0],v:seed[1]})
    src=tuple([sp.Rational(-119,128),sp.Rational(-135,169)])
    sourceVal=p.subs({u:src[0],v:src[1]})
    assert sourceVal==sp.Rational(79514590977,3041632256)
    current={seed};seen=set(current)
    for i in range(depth):
        nxt=set()
        for t,w in current:
            for h,k in others(t,w):
                if max(abs(z).bit_length() for q in [h,k] for z in map(int,q.as_numer_denom()))>H:continue
                nxt.update(sym(h,k))
        current=nxt-seen;seen.update(current)
    out=[]
    for t,w in sorted(seen):
        a,b,c=triple(Q(t),Q(w))
        if not all([a,b,c]) or len({a,b,c})<3:continue
        if any(root(1+i*j) is None for i,j in [(a,b),(a,c),(b,c),(a,a),(b,b)]):continue
        rs=ec((a,b,c));S=Q(1),root(value(rs,Q(1)));assert mul(rs,S,3) is None
        out.append(dict(uv=[str(t),str(w)],abc=[str(a),str(b),str(c)]))
    return dict(depth=depth,maxBits=H,displayedSourceCurveAtPrintedPair=str(sourceVal),sourceCurveSeed=list(map(str,seed)),knownParameterPoints=len(seen),special=out)
if __name__=='__main__':print(json.dumps(run(int(sys.argv[1]),int(sys.argv[2])),separators=(',',':')))
