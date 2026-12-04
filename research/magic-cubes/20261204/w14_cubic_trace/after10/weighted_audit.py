"""Independent shared fiber-3 group, descent and finite saturation checks."""
from fractions import Fraction as Q
from pathlib import Path
from itertools import accumulate
from math import gcd,prod
import json
import sympy as sp

here=Path(__file__).resolve().parent
owner=here.parent.parent/'w14_constructive'
rows=(owner/'weighted_rank4_model.tsv').read_text().splitlines()
d=int(rows[0]); points=[tuple(map(Q,r.split())) for r in rows[1:]]
p0,p1,p2,k1,k2,k3,g=points
one=(Q(0),Q(4*d))

def cube(f):
    f=Q(f);a,yes=sp.integer_nthroot(abs(f.numerator),3);b,also=sp.integer_nthroot(f.denominator,3)
    return Q(a if f>=0 else -a,b) if yes and also else None

def add(P,R,p=None):
    if P is None:return R
    if R is None:return P
    x,y=P;u,v=R
    if p:
        if x==u and not (y+v)%p:return None
        n,b=(3*x*x,2*y) if x==u else (v-y,u-x)
        s=n*pow(b,-1,p)%p;z=(s*s-x-u)%p
        return z,(s*(x-z)-y)%p
    if x==u and y==-v:return None
    s=3*x*x/(2*y) if x==u else (v-y)/(u-x)
    z=s*s-x-u
    return z,s*(x-z)-y

def mul(n,P,p=None):
    if n<0:return mul(-n,(P[0],(-P[1])%p if p else -P[1]),p)
    R=None
    while n:
        if n%2:R=add(R,P,p)
        P=add(P,P,p);n//=2
    return R

def red(P,p):
    if P[0].denominator%p==0:
        assert P[1].denominator%p==0;return None
    return tuple(int(x.numerator*pow(x.denominator,-1,p)%p) for x in P)

def ind(row,basis,l):
    t=row.copy()
    for j,a in sorted(basis.items()):
        m=t[j];t=[(x-m*y)%l for x,y in zip(t,a)]
    if not any(t):return False
    j=next(i for i,a in enumerate(t) if a);scale=pow(t[j],-1,l)
    basis[j]=[v*scale%l for v in t];return True

def saturation():
    cert=[]
    for prime_index in sp.primerange(2,180):
        l=int(prime_index); basis={};chosen=[]
        pts=[p0,p1,p2,g]+([one] if l==3 else [])
        for u in range(1,15000):
            q=l*u-1
            if q<5 or q%3!=2 or u%l==0 or not sp.isprime(q) or d%q==0:continue
            images=[mul(u,red(P,q),q) for P in pts]
            if not any(images):continue
            gen=next(i for i in images if i is not None)
            log={None:0};a=gen
            for j in range(1,l): log[a]=j;a=add(a,gen,q)
            assert a is None and len(log)==l and all(k in log for k in images)
            row=[log[k] for k in images]
            if ind(row,basis,l):chosen.append([q,row])
            if len(basis)==len(pts):break
        assert len(basis)==len(pts),(l,chosen)
        cert.append([l,chosen])
    return cert

def main():
    low=(81,145,300);hi=(456,460,495)
    gap=hi[0]**3-low[0]**3;assert all(y**3-x**3==gap for x,y in zip(low,hi))
    v=Q(low[2]**3-low[1]**3,low[2]**3-low[0]**3);W=v*(1-v);c=cube(W/d);assert c
    def point(a,b): return -4*W*a*b/c**2,4*d*(2*v*a**3-1)
    assert [p0,p1,p2]==[point(Q(1),Q(1)),point(Q(low[0],low[1]),Q(low[2],low[1])),point(Q(hi[0],hi[1]),Q(hi[2],hi[1]))]
    x,y=Q(13745,6526),Q(1722997494887,21294338)
    assert y*y+x*x*y==33287488904*x**4+9284878029*x**3-118394746533*x*x-80404152255*x-40698334374
    X=Q(357587440544730124856389652906804652,3855379437760009596649)
    Y=Q(213832335181028987473158482891278164848320675440768036,239387070541027491663948399924107)
    B=-432*d*d
    assert Y*Y==X**3+B
    assert g==((X+4*B/X**2)/9,Y*(1-8*B/X**3)/27)
    assert all(y*y==x*x*x+16*d*d for x,y in points)
    assert [k1,k2,k3]==[add(p1,mul(-1,p0)),add(p2,mul(-1,p0)),mul(3,p0)]
    # Reconstruct the minimal model and all four points in its stored input.
    s=(owner/'weighted_rank4_sat.in').read_text().split();assert list(map(int,s[1:7]))==[0,0,1,0,(d*d-1)//4,4]
    given=list(map(int,s[7:]))
    for i,P in enumerate([p0,p1,p2,g]):
        x,y,z=given[3*i:3*i+3];assert 4*Q(x,z)==P[0] and 8*Q(y,z)+4==P[1]
    def alpha(P):return P[1]+4*d
    assert cube(alpha(g)) and cube(alpha(p1)/alpha(p0)) and cube(alpha(p2)/alpha(p0))
    def subvalue(q,p):
        def val(n):
            e=0
            while n%p==0:n//=p;e+=1
            return e
        return (val(q.numerator)-val(q.denominator))%3
    mat=[[subvalue(alpha(pt),l) for pt in (p0,one)] for l in (7,13)]
    assert mat==[[2,1],[0,1]]
    # Orders 12 and 18 bound rational torsion by 6. Rational 2-torsion would require 16d^2 a cube.
    sizes=[1+sum(1 for x in range(p) for y in range(p) if (y*y-x*x*x-16*d*d)%p==0) for p in (11,17)]
    assert sizes==[12,18] and not cube(16*d*d) and mul(3,one) is None
    print('weights, four supplied points, minimal change verified; torsion reduction orders',sizes,'descent minor',mat)
    cert=saturation();print('saturation prime count',len(cert),'total finite rows',sum(len(xs) for l,xs in cert),'max q',max(q for l,xs in cert for q,v in xs))
    (here/'prime_rows.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
    for row in (owner/'weighted_rank4_candidates.tsv').read_text().splitlines():
        ns=list(map(int,row.split()));P=p0
        for n,pt in zip(ns,(k1,k2,k3,g)):P=add(P,mul(n,pt))
        b=alpha(P)/(8*d);r=cube(b/v);s=cube((1-b)/(1-v))
        if r==1:
            assert P==p0;print(ns,'pivot');continue
        scale=cube(Q(low[1]**3-low[0]**3,1)/(1-r**3))
        col=tuple(a*scale for a in (r,1,s));assert col in (low,hi)
        print(ns,'column',tuple(map(int,col)))
if __name__=='__main__':main()
