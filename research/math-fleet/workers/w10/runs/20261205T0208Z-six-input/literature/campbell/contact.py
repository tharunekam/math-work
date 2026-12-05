"""Opposite-side double contact from G. Campbell, JIS 6 (2003), Article 03.1.3."""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import json
from math import gcd,isqrt,prod

@lru_cache(maxsize=65536)
def factor_mask(n):
    m=0;d=2
    while d*d<=n:
        if n%d==0:
            e=0
            while not n%d:n//=d;e^=1
            if e:m^=1<<d
        d=3 if d==2 else d+2
    if n>1:m^=1<<n
    return m

def sextets(a,X):
    masks=[factor_mask(1+a*i) for i in range(X+1)]
    groups=defaultdict(list)
    for i,j,k in combinations(range(1,X+1),3):
        groups[masks[i]^masks[j]^masks[k]].append((i,j,k))
    for tr in groups.values():
        for i,j,k in tr:
            for x,y,z in tr:
                if k<x: yield (i,j,k,x,y,z)

def data(xs):
    e=[1]+[0]*6
    for x in xs:
        for i in range(6,0,-1):e[i]+=x*e[i-1]
    D=128;p2=-64*e[1];p1=16*(4*e[2]-e[1]**2);p0=-64*e[3]-p2*p1//D
    q=D*D*e[4]-p1*p1-2*p2*p0
    assert q%(2*D)==0
    E=q//(2*D);K0=p0*p0-D*D*e[6];K1=2*p1*p0+D*D*e[5]
    return D,p2,p1,p0,E,K0,K1

def contact(xs,a):
    D,p2,p1,p0,E,K0,K1=data(xs)
    if not E:return
    H=prod(1+a*x for x in xs);h=isqrt(H)
    assert h*h==H
    ps=p0*a**3-p1*a*a+p2*a-D
    for signed in [-h,h]:
        den=D*signed-ps
        if not den:continue
        m=-den-E*a**4;n=a*den
        g=gcd(m,n);m//=g;n//=g
        if n<0:m=-m;n=-n
        f3=n*n*(K1+2*E*p2)+2*m*n*D*E
        f2=n*n*(K0+2*E*p1)-2*m*n*(K1+E*p2)-2*D*E*m*m
        f1=K1*m*m-2*m*n*(K0+E*p1)+2*E*p0*n*n
        f0=K0*m*m-2*m*n*E*p0+E*E*n*n
        assert f0*a**3-f1*a*a+f2*a-f3==0
        yield (m,n),(f0,f1,f2,f3)

def analyze(xs,a,stats):
    for r,f in contact(xs,a):
        stats['charts']+=1
        f0,f1,f2,f3=f
        if min(f)<=0 or f1<(3*a+3)*f0: continue
        stats['positiveRatio']+=1
        if isqrt(f0)**2!=f0:continue
        stats['squareConstant']+=1
        if any(z%f0 for z in f[1:]):continue
        S,B,C=[z//f0 for z in f[1:]]
        if C%a:continue
        P=C//a;T=S-a;disc=T*T-4*P
        if disc<=0 or isqrt(disc)**2!=disc or (T-isqrt(disc))%2: continue
        b=(T-isqrt(disc))//2;c=T-b
        if not a<b<c or a*b+a*c+b*c!=B: continue
        roots=[isqrt((1+a*x)*(1+b*x)*(1+c*x)) for x in xs]
        assert all(y*y==(1+a*x)*(1+b*x)*(1+c*x) for x,y in zip(xs,roots))
        stats['hits'].append(dict(A=[a,b,c],xs=xs,ys=roots,r=r))

def main():
    p=argparse.ArgumentParser();p.add_argument('X',type=int);p.add_argument('amin',type=int);p.add_argument('amax',type=int);ar=p.parse_args()
    for a in range(ar.amin,ar.amax+1):
        st=dict(X=ar.X,a=a,sextets=0,charts=0,positiveRatio=0,squareConstant=0,hits=[])
        for xs in sextets(a,ar.X):
            st['sextets']+=1;analyze(xs,a,st)
        print(json.dumps(st),flush=True)
if __name__=='__main__': main()
