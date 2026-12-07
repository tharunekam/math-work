"""Find exact single affine-trace certificates and explicit primitive-column matchings."""
import json
import sys
from collections import defaultdict
from math import gcd

def primes(n):
    out=[];v=n
    for p in range(2,n+1):
        if v%p==0:
            out.append(p)
            while v%p==0:v//=p
    return out

def det(M,m):
    a,b,c,d=M
    return (a*d-b*c)%m

def trace(M,A,m):
    a,b,c,d=M;e,f,g,h=A
    return (a*e+b*g+c*f+d*h)%m

def prime_affine(X,p):
    # Row-reduce just the four coefficients of a matrix functional.
    A=next(iter(X))
    basis={}
    for M in X:
        a,b,c,d=((x-y)%p for x,y in zip(M,A));r=[a,c,b,d]
        for j in sorted(basis):
            k=r[j]
            if k:r=[(v-k*w)%p for v,w in zip(r,basis[j])]
        j=next((i for i,v in enumerate(r) if v),None)
        if j is None:continue
        u=pow(r[j],-1,p);basis[j]=[v*u%p for v in r]
        if len(basis)==4:return None
    vectors=[]
    for j in range(4):
        if j in basis:continue
        h=[0]*4;h[j]=1
        for i in sorted(basis,reverse=True):
            h[i]=-sum(basis[i][k]*h[k] for k in range(i+1,4))%p
        vectors.append(h)
    options=vectors+[[ (a+b)%p for a,b in zip(v,w)] for i,v in enumerate(vectors) for w in vectors[:i]]
    for M in options:
        if det(M,p):
            t=trace(M,A,p);assert all(trace(M,Y,p)==t for Y in X)
            return p,M,t
    return None

def affine(X,n):
    moduli=[p for p in primes(n) if p>2]
    for p in moduli:
        ans=prime_affine(X,p)
        if ans:return ans
    if n%4==0:
        from itertools import product
        a=next(iter(X))
        for M in product(range(4),repeat=4):
            if det(M,4)%2==0:continue
            t=trace(M,a,4)
            if all(trace(M,v,4)==t for v in X):return 4,M,t
    return None

def neighbors(A,n):
    a,b,c,d=A
    return [(a,b,c,d),(a,(b+a)%n,c,(d+c)%n),(a,(b-a)%n,c,(d-c)%n),
            (b,(-a)%n,d,(-c)%n)]

def column_test(X,n):
    heavy=set()
    for A in X:
        _,forward,back,_=neighbors(A,n)
        if forward in X or back in X or neighbors(forward,n)[1] in X:
            heavy.add((A[0],A[2]))
    reserved=set()
    for A in X:
        if (A[0],A[2]) in heavy:
            rotated=neighbors(A,n)[3]
            if (rotated[0],rotated[2]) in heavy:return False,len(heavy)
            reserved.update((A,rotated))
    for A in X:
        if (A[0],A[2]) in heavy:continue
        available=[u for u in neighbors(A,n)[:3] if u not in reserved]
        if len(available)<2:return False,len(heavy)
        reserved.update(available[:2])
    assert len(reserved)==2*len(X)
    return True,len(heavy)

def two_match(X,n):
    # Four possible marks.  Looking up each target's present owner computes
    # augmenting paths without ever materializing the full ambient group.
    sources=sorted(X)
    graph=[neighbors(A,n) for A in sources]
    owner={}
    def augment(i,seen):
        for t in graph[i//2]:
            if t in seen:continue
            seen.add(t);j=owner.get(t)
            if j is None or augment(j,seen):
                owner[t]=i
                return True
        return False
    count=0
    for i in range(2*len(sources)):
        if augment(i,set()):count+=1
    return count

def records(path):
    for line in open(path):
        x=json.loads(line);n=x['n']
        if 'selected' in x:
            rank=x['rank'];D=len(rank)-1;X=set();layers=defaultdict(list)
            for j,*v in x['selected']:layers[j].append(tuple(v))
            for j in range(D,x['j']-1,-1):
                X.update(layers[j]);assert len(X)==sum(rank[j:])
                yield n,D,j,rank,X
        else:
            rank=x['signed'];D=len(rank)-1;X=set(map(tuple,x['terminal']))
            assert len(X)==rank[-1]
            yield n,D,D,rank,X

if __name__=='__main__':
    sys.setrecursionlimit(100000)
    known=set()
    for path in sys.argv[1:]:
        for n,D,j,rank,X in records(path):
            if (n,j) in known or n<3 or j<1:continue
            known.add((n,j))
            form=affine(X,n)
            light,h=column_test(X,n)
            match=two_match(X,n)
            assert match<=len(X)+rank[j-1]
            if form or light:assert match==2*len(X)
            print(json.dumps(dict(n=n,D=D,j=j,mass=len(X),sphere=rank[j],previous=rank[j-1],
                   affine=form,heavyColumns=h,column=light,matched=match,descent=match>=len(X)+rank[j]),separators=(',',':')),flush=True)
