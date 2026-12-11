"""Exact repeated-context Gaussian mask, with all mixed Cartesian distances."""
from itertools import product
from math import gcd,isqrt
from collections import Counter,defaultdict
import json
def mul(z,w):
    x,y=z;a,b=w;return x*a-y*b,x*b+y*a
def add(z,w):return z[0]+w[0],z[1]+w[1]
def bar(z):return z[0],-z[1]
def N(z):return z[0]**2+z[1]**2
def prime(n):return n>1 and all(n%d for d in range(2,isqrt(n)+1))
U,W=(3,2),(1,2)
U2,W2=(2,1),(2,3)
def rows():
    used={5,13};out=[]
    for a in range(1,301,2):
        for b in range(2,2000,2):
            p=(a,b);x,y=mul((2,2),bar(p));r,s=mul(U,p);v0=mul((x-r,y-s),bar(W))
            if any(c%5 for c in v0):continue
            v=tuple(c//5 for c in v0);pn,vn=N(p),N(v)
            if vn%5 or vn%25==0 or pn in used or vn//5 in used or pn==vn//5 or not prime(pn) or not prime(vn//5) or gcd(*v)!=1:continue
            assert N(add(mul(U,p),mul(W,v)))==8*pn
            assert N(add(mul(U2,p),mul(W2,v)))==8*vn
            out.append((p,v));used.update((pn,vn//5))
            if len(out)==8:return out
    raise ValueError('row search')
def run(L,control,base):
    R=[(p,bar(v) if control and i%2==0 else v) for i,(p,v) in enumerate(base[:L])]+[(U,W),(U2,W2)]
    used={N(z) for r in R for z in r}|{N(v)//5 for p,v in R[:L]};candidate=1009
    def fresh():
        nonlocal candidate
        while True:
            p=candidate;candidate+=4
            if p in used or not prime(p):continue
            for a in range(1,isqrt(p)+1,2):
                b=isqrt(p-a*a)
                if b>0 and b%2==0 and a*a+b*b==p:used.add(p);return a,b
    R=[(p,v,fresh()) for p,v in R];tail=[fresh() for _ in range(3)];Q=1
    for z in [z for r in R for z in r]+tail:Q*=N(z)
    def point(t,a,sign):
        z=(1,0)
        for i,r in enumerate(R):
            for k,f in enumerate(r):
                if k==(t>>i)&1:f=(N(f),0)
                elif (a&(k+1)).bit_count()%2:f=bar(f)
                z=mul(z,f)
        for k,f in enumerate(tail):
            if (a&(k+1)).bit_count()%2:f=bar(f)
            z=mul(z,f)
        assert not z[0]%2 and z[1]%2
        return sign*z[0]//2,(sign*z[1]-1)//2
    types=[[t for t in range(1<<(L+2)) if (t&((1<<L)-1)).bit_count()%2==c and (t>>L).bit_count()%2==c] for c in range(2)]
    A,B=sets=[[point(t,a,1-2*c) for t in types[c] for a in range(4)] for c in range(2)]
    n=len(A);assert len(B)==n and len(set(A+B))==2*n
    def D(a,b):return (a[0]-b[0])**2+(a[1]-b[1])**2
    palette=set();reverse=[set() for _ in range(n)];minimum=n;G=0
    for a in A:
        pin=set()
        for i,b in enumerate(B):
            d=D(a,b);assert d>0
            palette.add(d);pin.add(d);reverse[i].add(d);G=gcd(G,d) if G!=65 else G
            assert d%65==0
        minimum=min(minimum,len(pin))
    maps=[dict(zip(ts,s[::4])) for ts,s in zip(types,sets)]
    selected=Counter();by=[Counter(),Counter()];pins=[defaultdict(Counter),defaultdict(Counter)];E=0
    for t in types[0]:
        for i in range(L):
            for j in range(2):
                k=L+j
                if ((t>>i)^(t>>k))&1:continue
                u=t^(1<<i)^(1<<k);d=D(maps[0][t],maps[1][u]);assert d in palette
                selected[d]+=1;by[j][d]+=1;pins[0][t][d]+=1;pins[1][u][d]+=1;E+=1
                if not control:
                    f=2*Q*N(R[i][j])
                    for h,r in enumerate(R):
                        if h!=i and h!=k:f*=N(r[(t>>h)&1])
                    assert d==f
    if not control:
        assert len(selected)==2**L and set(selected.values())=={L}
        assert E==L*2**L and len(set(by[0])&set(by[1]))==2**L-2
    radius=max((2*x)**2+(2*y+1)**2 for x,y in A+B)
    assert radius<Q**4
    return dict(L=L,control=control,n=n,K=len(palette),gcd=str(G),selectedEdges=E,selectedPalette=len(selected),contextPalettes=list(map(len,by)),overlap=len(set(by[0])&set(by[1])),selectedHistogram=dict(Counter(selected.values())),minA=minimum,minB=min(map(len,reverse)),maxPinA=max(max(c.values()) for c in pins[0].values()),maxPinB=max(max(c.values()) for c in pins[1].values()),pinMultiplicity=[sum(max(c.values())>=2 for c in m.values()) for m in pins],rawRadius2=str(radius),Q=str(Q),rows=R,tail=tail,completeEdges=n*n)
if __name__=='__main__':
    base=rows();print(json.dumps([run(L,c,base) for L,c in product([4,6,8],[False,True])],indent=2))
