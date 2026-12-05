"""Generate split Campbell cubics from one genus-two point and normalize six marks."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd,lcm,isqrt,prod
import argparse,json
from contact import data

def quadratic(a,b,c):
    if not a:return [] if not b else [Q(-c,b)]
    d=b*b-4*a*c
    if d<0:return []
    v=isqrt(d)
    return [] if v*v!=d else list({Q(-b+v,2*a),Q(-b-v,2*a)})

def cubic(abc):
    a,b,c=abc
    return (-a*b*c,a*b+a*c+b*c,-a-b-c)

def points(xs,k):
    D,p2,p1,p0,E,K0,K1=k
    if not E:return {}
    pts={}
    def insert(r):
        if r in pts or r in xs:return
        p,q=r.as_integer_ratio();g=prod(p-q*x for x in xs)
        if g>0 and isqrt(g)**2==g:pts[r]=isqrt(g)
    for others in combinations(xs[1:],2):
        P=(xs[0],)+others;R=tuple(x for x in xs if x not in P)
        c,b,a=[i-j for i,j in zip(cubic(P),cubic(R))]
        for v in quadratic(a,b,c):insert(v)
    for v in quadratic(-2*D*E,K1,K0):insert(v)
    return pts

def charts(xs,k,sigma,yn):
    D,p2,p1,p0,E,K0,K1=k;p,q=sigma.as_integer_ratio()
    ps=D*p**3+p2*p*p*q+p1*p*q*q+p0*q**3
    for sg in [-1,1]:
        g=sg*D*yn-ps
        if not g:continue
        rho=Q(p*g-E*q**4,q*g);m,n=rho.as_integer_ratio()
        f3=n*n*(K1+2*E*p2)+2*m*n*D*E
        if not f3:continue
        f2=n*n*(K0+2*E*p1)-2*m*n*(K1+E*p2)-2*D*E*m*m
        f1=K1*m*m-2*m*n*(K0+E*p1)+2*E*p0*n*n
        f0=K0*m*m-2*m*n*E*p0+E*E*n*n
        assert ((f3*p+f2*q)*p+f1*q*q)*p+f0*q**3==0
        fac=quadratic(q*q*f3,q*(q*f2+p*f3),q*q*f1+p*q*f2+p*p*f3)
        if len(fac)!=2 or sigma in fac:continue
        roots=tuple(sorted([sigma,*fac]))
        if set(roots).intersection(xs):continue
        for x in xs:
            y2=((f3*x+f2)*x+f1)*x+f0
            assert y2>0 and isqrt(y2)**2==y2
        yield rho,roots

def normalize(roots,xs):
    stats=dict(real=0,divisor=0,origins=0);ok=[]
    for pole in [None,*roots]:
        conv=lambda z:Q(z) if pole is None else 1/(z-pole)
        B=sorted(roots if pole is None else [Q(0),*[conv(z) for z in roots if z!=pole]])
        W=B[-1]-B[0];T=list(map(conv,xs))
        for sign in [1,-1]:
            far=B[0] if sign==1 else B[-1]
            u=[sign*(x-far) for x in T]
            if min(u)<=2*W:continue
            stats['real']+=1
            g=Q(gcd(*(v.numerator for v in u)),lcm(*(v.denominator for v in u)))
            if g<=W:continue
            stats['divisor']+=1
            frac=g/W;hi=(frac.numerator-1)//frac.denominator
            for j in range(1,hi+1):
                O=far+sign*g/j;ds=[sign*(O-b) for b in B]
                if min(ds)<=0:continue
                L=Q(lcm(*(v.numerator for v in ds)),gcd(*(v.denominator for v in ds)))
                ins=[sign*(t-O)/L for t in T]
                if any(v.denominator!=1 or v<=0 for v in ins):continue
                stats['origins']+=1
                A=sorted(int(L/d) for d in ds);X=sorted(map(int,ins))
                Y=[isqrt(prod(1+a*x for a in A)) for x in X]
                if all(y*y==prod(1+a*x for a in A) for x,y in zip(X,Y)):
                    ok.append(dict(A=A,X=X,Y=Y))
    return stats,ok

def run(X,minimum):
    stats=dict(maximum=X,minimum_diameter=minimum,shapes=0,points=0,split=0,real=0,divisor=0,origins=0,hits=[],controls=[])
    for seq in combinations(range(1,X+1),5):
        if seq[-1]<minimum or gcd(*seq)>1:continue
        # Reversing the order of the line gives an equivalent shape.
        mirror=tuple(seq[-1]-x for x in reversed((0,)+seq[:-1]))
        if seq>mirror:continue
        xs=(0,)+seq;stats['shapes']+=1
        k=data(xs);pts=points(xs,k);stats['points']+=len(pts);seen=set()
        for sig,yn in pts.items():
            for rho,roots in charts(xs,k,sig,yn):
                if roots in seen:continue
                seen.add(roots);stats['split']+=1
                counts,hits=normalize(roots,xs)
                for z in counts:stats[z]+=counts[z]
                stats['controls'].append(dict(xs=xs,sigma=str(sig),rho=str(rho),roots=list(map(str,roots))))
                stats['hits'].extend(hits)
    return stats
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('X',type=int);p.add_argument('minimum',type=int,nargs='?',default=1);args=p.parse_args()
    print(json.dumps(run(args.X,args.minimum)))
