"""Independent integer-coordinate replay of product-residues.js configurations."""
import itertools as it
import math
import json
import hashlib
from collections import defaultdict
from functools import reduce

def times(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(a): return a[0]**2+a[1]**2
def factor(p):
    for i in range(1,math.isqrt(p)+1,2):
        j=math.isqrt(p-i*i)
        if i*i+j*j==p:return (i,j)
    raise ValueError(p)
def prime(p): return p>1 and all(p%i for i in range(2,math.isqrt(p)+1))
S=[13,17,41]; E=[1009,1013,10009,10037]

def make(l,flip,cls):
    opt=[]
    for i,p in enumerate(S):
        a,b=factor(p)
        if flip and i==0:b=-b
        opt.append([(a,b),(a*a-b*b,-2*a*b),(p,0)])
    for p in E[:l]:
        a,b=factor(p);opt.append([(a,b),(a,-b)])
    rows=[]
    for word in it.product(*[range(len(o)) for o in opt]):
        if cls is not None and sum(word[:3])%3!=cls:continue
        z=reduce(times,(opt[i][v] for i,v in enumerate(word)),(1,0))
        rows.append((word,z))
    return rows

def case(l,large,control,asym):
    X=make(l,False,0 if asym else None);Y=make(l,control,1 if asym else None)
    T2=max(norm(z) for _,z in X)*max(norm(z) for _,z in Y)
    G=(1,2);fixed=[5];p=1000001
    while large and norm(G)<=4*T2:
        if prime(p):G=times(G,factor(p));fixed.append(p)
        p+=4
    Q=norm(G);A=[times(G,z) for _,z in X];B=[(-a,b) for a,b in (times(G,z) for _,z in Y)]
    n=len(A);assert n==len(B)==len(set(A))==len(set(B)) and not set(A)&set(B)
    A=[((a-1)//2,b//2) for a,b in A];B=[((a-1)//2,b//2) for a,b in B]
    labels=set();cells=set();bylabel=defaultdict(set);selected=set();selectedEdges=0;profiles=set();pinA=[];pinB=[set() for _ in B]
    for i,(a,b) in enumerate(A):
        row=set()
        for j,(c,d) in enumerate(B):
            D=(a-c)**2+(b-d)**2;row.add(D);pinB[j].add(D);labels.add(D)
            w,x=X[i];v,y=Y[j];r,s=sorted([norm(x),norm(y)]);cell=(r,s,times(x,y));cells.add(cell);bylabel[D].add(cell)
            if all(k+h==1 for k,h in zip(w[3:],v[3:])):selected.add(D);selectedEdges+=1
            assert all(D%p for p in fixed)
            profile=[]
            for p in S+E[:l]:
                val=0;m=D
                while m%p==0:m//=p;val+=1
                profile.append(val)
            profiles.add(tuple(profile))
        pinA.append(len(row))
    # Every label/product collision obeys the ideal congruence. This independent test uses
    # Cartesian divisibility of the difference times G rather than modular evaluation.
    for fiber in bylabel.values():
        z=next(iter(fiber))[2]
        for _,_,w in fiber:
            v=times(G,(z[0]-w[0],z[1]-w[1]));assert v[0]%Q==v[1]%Q==0
    assert Q<=4*T2 or len(labels)==len(cells)
    return dict(l=l,large=large,control=control,asym=asym,n=n,K=len(labels),cells=len(cells),cellLoss=len(cells)-len(labels),maxCellFiber=max(map(len,bylabel.values())),minPinA=min(pinA),minPinB=min(map(len,pinB)),gcdAfterSimilarity=str(reduce(math.gcd,labels)),selectedK=len(selected),selectedEdges=selectedEdges,signatures=len(profiles),strict=Q>4*T2,digest=hashlib.sha256(('\n'.join(map(str,sorted(labels)))+'\n').encode()).hexdigest())

if __name__=='__main__':
    rows=[case(l,False,c,False) for l in range(5) for c in [False,True]]
    rows += [case(l,True,c,False) for l in range(3) for c in [False,True]]
    rows += [case(l,g,False,True) for l in range(4) for g in [False,True]]
    result=dict(totalEdges=sum(r['n']**2 for r in rows),rows=rows)
    print(json.dumps(result,separators=(',',':')))
