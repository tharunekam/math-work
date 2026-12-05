from itertools import product
from collections import Counter, defaultdict
from math import gcd, prod
import json


def mul(z,w):
    x,y=z; u,v=w
    return x*u-y*v,x*v+y*u

def norm(z): return sum(x*x for x in z)
def plus(z,w): return tuple(x+y for x,y in zip(z,w))
def minus(z,w): return tuple(x-y for x,y in zip(z,w))
def nearest(a,b): return ((abs(a)+b//2)//b)*(1 if a>=0 else -1)
def factor(p):
    return next((a,b) for a in range(1,p) for b in range(1,p) if a*a+b*b==p)

def run():
    rows=[]
    tags=[t for t in product((0,1),repeat=8) if sum(t[:3])%2==sum(t[3:])%2==0]
    for ps in [(5,13,17,29,37,41,53,61),(5,13,17,101,109,113,137,149),(5,13,17,1009,1013,1021,1033,1049)]:
        factors=[factor(p) for p in ps]
        rs=[-a*pow(b,-1,p)%p for p,(a,b) in zip(ps,factors)]
        P=prod(ps); pools=[]
        for tag in tags:
            z=(0,0); G=(1,0)
            for p,r,g,s in zip(ps,rs,factors,tag):
                L=lambda w:(w[0]+r*w[1])%p
                k=(s-L(z))*pow(L(G),-1,p)%p
                z=plus(z,mul(G,(k,0))); G=mul(G,g)
            a,b=G; h=mul(z,(a,-b)); z=minus(z,mul(G,tuple(nearest(x,P) for x in h)))
            points=sorted((plus(z,mul(G,c)) for c in product(range(-4,5),repeat=2)),key=lambda w:(norm(w),*w))
            pools.append(points)
        for q in (1,2,4):
            A=[pool[i] for pool in pools for i in range(0,2*q,2)]
            B=[pool[i] for pool in pools for i in range(1,2*q,2)]
            assert len(set(A+B))==len(A)+len(B)
            hist=Counter(); V=set(); groups=defaultdict(set); signs=defaultdict(set)
            for a,b in product(A,B):
                v=minus(a,b); t=norm(a)+norm(b)-2*sum(x*y for x,y in zip(a,b)); V.add(v);hist[t]+=1
                s=tuple((v[0]+r*v[1])%p for p,r in zip(ps,rs)); assert all(x in (0,1,p-1) for x,p in zip(s,ps)); assert 0 in s[:3] and 0 in s[3:]
                d=prod(p for p,x in zip(ps,s) if x==0);assert t%d==0
                groups[d,t].add(v); signs[d,t].add(s)
            one=forced=multi=0; maximum=0
            for (d,t),vs in groups.items():
                J=(1,0)
                for p,g in zip(ps,factors): J=mul(J,mul(g,g) if d%p==0 else (p,0))
                assert norm(J)==P*P
                sq={mul(v,v) for v in vs}; first=next(iter(sq));bar=(J[0],-J[1])
                for w in sq: assert all(x%(P*P)==0 for x in mul(minus(w,first),bar))
                assert len(sq)<= (1 if P>2*t else max(1,7*t//P))
                one+=len(sq)==1; forced+=P>2*t; multi+=len(signs[d,t])>1; maximum=max(maximum,len(sq))
            rows.append(dict(primes=ps,q=q,n=len(A),K=len(hist),vectorCount=len(V),supportNormGroups=len(groups),groupsWithMultipleSigns=multi,oneSquareGroups=one,forcedOneSquareGroups=forced,maxSquaresInGroup=maximum,energy=sum(m*m for m in hist.values()),gcd=gcd(*hist),X=max(hist)))
    return rows

if __name__=='__main__': print(json.dumps(run(),separators=(',',':')))
