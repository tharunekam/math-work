"""Research only. Independent integer reconstruction of compact full-type masks."""
from math import gcd, isqrt, prod
from itertools import product
from collections import Counter, defaultdict
import json
P=((5,13,17,29,37),(1009,1013,1021,1033,1049))
ps=sum(P,()); q=prod(ps)
S=isqrt(q*max(P[0])*max(P[1])); h=(7*S,5*S); h2=(6*S,5*S)
def mul(a,b): return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]
def N(p): return sum(x*x for x in p)
def dist(a,b): return sum((x-y)**2 for x,y in zip(a,b))
def near(t,m): return (1 if t>=0 else -1)*((2*abs(t)+m)//(2*m))
def split(p):
    for a in range(1,isqrt(p)+1):
        b=isqrt(p-a*a)
        if b>=a and a*a+b*b==p: return a,b
    raise ValueError(p)
def full(a): return gcd(q,*a)
def pool(center):
    result=[]
    for f,g in product(*P):
        z=f*g; factors=[split(p) for p in ps if p not in (f,g)]; choices=set()
        for signs in product((1,-1),repeat=len(factors)):
            alpha=(z,0)
            for (u,v),s in zip(factors,signs): alpha=mul(alpha,(u,s*v))
            den=N(alpha); assert den==q*z
            a,b=mul(center,(alpha[0],-alpha[1])); a,b=near(a,den),near(b,den)
            for i,j in product(range(-1,2),repeat=2):
                p=mul(alpha,(a+i,b+j))
                if p[1]>0 and full(p)==z:
                    assert N(p)%q==0
                    choices.add(p)
        result.append(sorted(choices,key=lambda p:(dist(center,p),p)))
    return result
pools=[pool(h),pool(h2)]
def diam2(C): return max(dist(a,b) for a in C for b in C)
def replay(A,B):
    n=len(A); assert n==len(B) and len(set(A))==n and len(set(B))==n and not set(A)&set(B)
    counts=Counter(); primitive=0
    for a,b in product(A,B):
        val=N(a)+N(b)-2*sum(x*y for x,y in zip(a,b)); assert val==dist(a,b)>0
        primitive=gcd(primitive,val); counts[val]+=1
        assert all(any(val%p==0 for p in block) for block in P)
    diam=[diam2(A),diam2(B)]; ordered=groups=nontriv=shared=radgcd=same=checks=maxfiber=0; minpin=n
    for C,O,D2 in ((A,B,diam[1]),(B,A,diam[0])):
        for a in C:
            rows=defaultdict(list); group=Counter();
            for b in O: rows[dist(a,b)].append(b)
            minpin=min(minpin,len(rows)); maxfiber=max(maxfiber,max(map(len,rows.values())))
            for row in rows.values():
                for b,c in product(row,row):
                    if b==c: continue
                    ordered+=1; x,y=b[0]-c[0],b[1]-c[1]; g=gcd(x,y); u,v=x//g,y//g; M=u*u+v*v; dot=a[0]*u+a[1]*v
                    E=prod(p for p in ps if dot%p==M%p==0); F=prod(p for p in ps if dot%p==0 and M%p); G=prod(p for p in ps if dot%p)
                    assert E*F*G==q and full(a)%F==g%G==M%E==0 and g*g*M<=D2
                    nontriv+=G>1
                    d0=gcd(full(b),full(c)); shared+=d0>1
                    U,V=N(b)//q,N(c)//q; radgcd+=gcd(U,V)>=500; same+=U==V
                    primes=[p for p in ps if d0%p==0]
                    for flags in product((False,True),repeat=len(primes)):
                        d=prod(p for p,on in zip(primes,flags) if on); assert g%d==0 and gcd(d,G)==1; checks+=1
                        group[(u,v,g,d,G,2**sum(G%p==0 for p in ps))]+=1
            for (u,v,g,d,G,cap),r in group.items():
                groups+=1
                assert r<=cap or (r-cap)**2*(d*G)**2*(u*u+v*v)<=cap**2*D2
    return dict(n=n,K=len(counts),edge=n*n,blockChecks=2*n*n,spectrum_gcd=str(primitive),ordered=ordered,groups=groups,nontriv=nontriv,fullPairChecks=checks,largeShared=shared,radGcdGe500=radgcd,sameRadius=same,minPin=minpin,maxFiber=maxfiber,diameterSquared=list(map(str,diam)),maxU=str(max(N(p)//q for p in A+B)),types=[len({full(p) for p in C}) for C in (A,B)])
results=[]
for k in (4,8,16):
    A=[p for row in pools[0] for p in row[:k]]
    for mode,source in [('paired-reflection',A),('separate-centers',[p for row in pools[1] for p in row[:k]])]:
        B=[(x,-y) for x,y in source]; results.append(dict(mode=mode,**replay(A,B)))
    # Additional genuinely co-located mask: alternating ranks within each type.
    A=[p for row in pools[0] for p in row[:2*k:2]]
    B=[p for row in pools[0] for p in row[1:2*k:2]]
    results.append(dict(mode='co-located-alternating',**replay(A,B)))
print(json.dumps(dict(q=str(q),candidateMin=[min(map(len,p)) for p in pools],results=results),indent=2))
