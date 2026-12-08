import json
from itertools import product, combinations
from math import gcd, prod, isqrt
from collections import Counter, defaultdict
P = ((5,13,17,29,37),(1009,1013,1021,1033,1049))
ps = sum(P, ())
q = prod(ps)
def N(z): return z[0]**2+z[1]**2
def dist(a,b): return (a[0]-b[0])**2+(a[1]-b[1])**2
def times(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def full(a,m): return gcd(m,gcd(*a))
def split(p):
    return next((i,isqrt(p-i*i)) for i in range(1,isqrt(p)+1) if isqrt(p-i*i)**2==p-i*i)
def build(mode,s):
    A,B=[],[]
    for i,j in product(range(5),repeat=2):
        f,g=P[0][i],P[1][j]
        flip=[]
        if mode=='cyclic' or mode=='minimal' and j==0: flip.append(P[0][(i+1)%5])
        if mode=='cyclic' or mode=='minimal' and i==0: flip.append(P[1][(j+1)%5])
        alpha=(f*g,0)
        for p in ps:
            if p in (f,g): continue
            x,y=split(p)
            alpha=times(alpha,(x,-y if p in flip else y))
        assert N(alpha)==q*f*g
        pts=sorted(product(range(-12,13),repeat=2),key=lambda a:(N(a),a))
        C=[[],[]]
        for u in pts:
            a=times(alpha,u)
            if full(a,q)==f*g: C[N(a)%2].append(a)
        A.extend(C[0][:s]); B.extend(C[1][:s])
    assert len(A)==len(B)==25*s
    return A,B

def summarize(A,B,m,blocks=()):
    assert len(set(A+B))==len(A)+len(B) and all(N(a)%m==0 for a in A+B)
    n=len(A)
    dd=[max(dist(a,b) for a,b in combinations(C,2)) for C in (A,B)]
    matrix=[[dist(a,b) for b in B] for a in A]
    labels=set(k for row in matrix for k in row)
    assert all(k>0 for k in labels)
    assert all(any(k%p==0 for p in block) for k in labels for block in blocks)
    primes=tuple(p for p in ps if m%p==0)
    roots={p:next(t for t in range(1,p) if (t*t+1)%p==0) for p in primes}
    counts=Counter()
    mins=n; mx=0; ratio=(0,1)
    for side,C,Opp,rows in ((0,A,B,matrix),(1,B,A,list(zip(*matrix)))):
        for a,row in zip(C,rows):
            z=full(a,m); groups=defaultdict(list)
            for k,b in zip(row,Opp): groups[k].append(b)
            mins=min(mins,len(groups)); counts['fibers']+=len(groups)
            for k,pts in groups.items():
                r=len(pts); e=m//gcd(m,k); L=m*e//z
                assert m%(e*z)==0
                mx=max(mx,r)
                if e>1: counts['nontrivE']+=1
                if 2*e*m>dd[1-side]*z:
                    assert r==1; counts['uniqueFar']+=1
                if r<2: continue
                counts['repeatFibers']+=1; counts['ordered']+=r*(r-1)
                if e>1: counts['nontrivRepeatedE']+=1
                num,den=r**3*e*m,dd[1-side]*z
                assert num<=512*den
                if num*ratio[1]>den*ratio[0]: ratio=(num,den)
                counts['cubeChecks']+=1
                for b,c in combinations(pts,2):
                    dx,dy=b[0]-c[0],b[1]-c[1]
                    assert dx%e==dy%e==0 and (dx*dx+dy*dy)%(2*L)==0 and dx*dx+dy*dy>=2*L
                    counts['confinementChecks']+=1
                    for p,t in roots.items():
                        if z%p==0: continue
                        if e%p==0: assert dx%p==dy%p==0
                        else:
                            # Use actual pin's oriented line, not just norm divisibility.
                            sign=1 if (a[0]+t*a[1])%p==0 else -1
                            assert (a[0]+sign*t*a[1])%p==0 and (dx+sign*t*dy)%p==0
                        counts['orientedResidueChecks']+=1
    fields=['fibers','ordered','confinementChecks','repeatFibers','uniqueFar','cubeChecks','nontrivE','nontrivRepeatedE','orientedResidueChecks']
    return dict(n=n,K=len(labels),gcd=str(gcd(*labels)),pairChecks=n*n,blockChecks=n*n*len(blocks),diam=list(map(str,dd)),minPin=mins,maxFiber=mx,maxCubeRatio=list(map(str,ratio)),**{k:counts[k] for k in fields})

def finite_fields():
    checks=0
    for p in (5,13,17,29,37,101):
        iso=[(x,y) for x,y in product(range(p),repeat=2) if x*y%p==0]
        for a in iso:
            groups=defaultdict(list)
            for b in iso: groups[(a[0]-b[0])*(a[1]-b[1])%p].append(b)
            for k,bs in groups.items():
                for b,c in combinations(bs,2):
                    if k: assert a!=(0,0) and b==c
                    elif a[0]: assert b[1]==c[1]==0
                    elif a[1]: assert b[0]==c[0]==0
                    checks+=1
    return checks

if __name__=='__main__':
    results=[dict(mode=mode,quota=s,**summarize(*build(mode,s),q,P)) for s in (4,8,16) for mode in ('aligned','minimal','cyclic')]
    stress=[]
    for m in (5,65,1105):
        C=sorted((z for z in product(range(-90,91),repeat=2) if N(z)<=8100 and N(z)%m==0),key=lambda a:(N(a),a))
        a,b=([z for z in C if N(z)%2==k] for k in (0,1)); n=min(len(a),len(b),220)
        stress.append(dict(q=m,**summarize(a[:n],b[:n],m)))
    print(json.dumps(dict(results=results,stress=stress,finiteFieldDistinctEqualLabelChecks=finite_fields()),indent=2))
