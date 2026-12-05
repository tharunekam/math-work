"""Prove a stopping bound for each chosen section along both positive Pell orbits."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt, lcm
import json
import sys

import surface as base
import pell_surface as conic

K, t = base.K, base.t
D = 33*t*t + 46*t + 17

class Quad:
    def __init__(self, a, b=0):
        self.a, self.b = K(a), K(b)
    def __add__(self, v):
        if not isinstance(v, Quad): v = Quad(v)
        return Quad(self.a+v.a, self.b+v.b)
    __radd__ = __add__
    def __neg__(self): return Quad(-self.a, -self.b)
    def __sub__(self, v): return self + (-v)
    def __rsub__(self, v): return (-self) + v
    def __mul__(self, v):
        if not isinstance(v, Quad): v = Quad(v)
        return Quad(self.a*v.a+self.b*v.b*D, self.a*v.b+self.b*v.a)
    __rmul__ = __mul__
    def __truediv__(self, v):
        if not isinstance(v, Quad): v = Quad(v)
        n = v.a*v.a-v.b*v.b*D
        return Quad((self.a*v.a-self.b*v.b*D)/n,(self.b*v.a-self.a*v.b)/n)
    def __eq__(self, v):
        if not isinstance(v, Quad): v=Quad(v)
        return self.a==v.a and self.b==v.b

def from_z(f):
    z = Quad(-27/(t-4),1/(t-4))
    def eval_poly(p):
        if not p: return Quad(0)
        v=Quad(0)
        for j in range(p.degree(),-1,-1):
            v=v*z+K(p.get((j,),0))
        return v
    return eval_poly(f.numer)/eval_poly(f.denom)

def add(p,q,A,B,C):
    if p is None: return q
    if q is None: return p
    x,y=p
    u,v=q
    if x==u:
        if y==-v: return None
        m=(3*A*x*x+2*B*x+C)/(2*y)
    else:
        m=(v-y)/(u-x)
    w=(m*m-B)/A-x-u
    return w,-y-m*(w-x)

def mul(p,n,addition):
    if not n: return None
    if n<0:
        q=mul(p,-n,addition)
        return None if q is None else (q[0],-q[1])
    q=mul(p,n//2,addition)
    q=addition(q,q)
    return addition(q,p) if n%2 else q

A,B,C=map(Quad,(base.A,base.B,base.C))
def qadd(p,q): return add(p,q,A,B,C)
gen=[tuple(from_z(v) for v in p) for p in conic.P[:3]]
torsion=[None]+[(Quad(x),Quad(y)) for x,y in base.T[1:]]
@cache
def multiple(j,n): return mul(gen[j],n,qadd)

def rational(c): return F(int(c.numerator),int(c.denominator))
def eval_poly(p,n):
    if not p: return F(0)
    v=F(0)
    for j in range(p.degree(),-1,-1):
        v=v*n+rational(p.get((j,),0))
    return v
def val(r,n):
    return eval_poly(r.numer,n)/eval_poly(r.denom,n)
def parts(r):
    if not r: return K.zero,K.zero
    u,v=divmod(r.numer,r.denom)
    return K(u),K(v)/K(r.denom)
def root_bound(p):
    if p.degree()==0: return 1
    m=max([F(0)]+[abs(rational(v)/rational(p.LC)) for (i,),v in p.items() if i<p.degree()])
    return 2+m.numerator//m.denominator

def known(t,s):
    return {t,4*t+1,(21*t+13+3*s)//2,(21*t+13-3*s)//2,
            (16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)}

@cache
def fiber(n,s):
    z=F(155,27) if n==4 else F(s-27,n-4)
    points=[tuple(val(f,z) for f in p) for p in conic.P[:3]]
    ta=[None]+[tuple(val(f,z) for f in p) for p in conic.T[1:]]
    b,c=12*n+7,12*n*n+19*n+8
    return points,ta,(b*c,b+c+b*c,1+b+c)
def specialize(n,s,indices):
    ps,ts,abc=fiber(n,s)
    def plus(p,q): return add(p,q,*abc)
    i,j,k,e=indices
    q=plus(plus(mul(ps[0],i,plus),mul(ps[1],j,plus)),plus(mul(ps[2],k,plus),ts[e]))
    return None if q is None else q[0]

def certify(x,indices):
    qa,a=parts(x.a)
    qb,b=parts(x.b)
    if not a and not b: return {'regular': True}
    L=1
    for q in (qa,qb):
        for c in q.numer.values():
            L=lcm(L,(rational(c)/rational(q.denom.LC)).denominator)
    a,b=a*L,b*L
    slope=F(0)
    if b and b.numer.degree()+1==b.denom.degree():
        slope=rational(b.numer.LC)/rational(b.denom.LC)
    if slope:
        m=isqrt(33*slope.numerator**2)//slope.denominator
        low=m if slope>0 else -m-1
        edges=[low,low+1]
    else:
        edges=[-1,0,1]
    limit=max(root_bound(a.denom),root_bound(b.denom))
    for h in edges:
        norm=(a-h)**2-D*b*b
        assert norm
        limit=max(limit,root_bound(norm.numer))
    hits=[]
    checked=0
    for n,s in [(4,27),(47,274)]:
        while n<limit:
            checked+=1
            try:
                v=val(x.a,n)+s*val(x.b,n)
            except ZeroDivisionError:
                # A pole in one conjugate can be removable on this exact branch.
                v=specialize(n,s,indices)
            if v is not None and v.denominator==1 and v>0:
                k=int(v)
                v2=(1+k)*(1+(12*n+7)*k)*(1+(12*n*n+19*n+8)*k)
                assert isqrt(v2)**2==v2
                hits.append([str(n),str(k),k in known(n,s)])
            n,s=1057*n+184*s+736,6072*n+1057*s+4232
    return {'bound':str(limit),'points_checked':checked,'positive':hits}
if __name__=='__main__':
    radius=int(sys.argv[1])
    for i,j,k in product(range(-radius,radius+1),repeat=3):
        if (i,j,k)<(0,0,0): continue
        q=qadd(qadd(multiple(0,i),multiple(1,j)),multiple(2,k))
        for e,h in enumerate(torsion):
            p=qadd(q,h)
            if p is None: continue
            indices=(i,j,k,e)
            print(json.dumps({'coefficients':indices,**certify(p[0],indices)},separators=(',',':')),flush=True)
