"""Exact 64-pattern Gram divisibility and normalized F9 two-label clique replay."""
from itertools import product
from collections import Counter
import json

def trim(a):
    a=list(a)
    while len(a)>1 and a[-1]==0: a.pop()
    return tuple(a)
def add(a,b): return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def scale(a,k): return trim([k*x for x in a])
def sub(a,b): return add(a,scale(b,-1))
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return trim(c)
def mod3(a): return trim([x%3 for x in a])
def div3(a,b):
    a=mod3(a); b=mod3(b); q=[0]*max(1,len(a)-len(b)+1)
    while a!=(0,) and len(a)>=len(b):
        k=len(a)-len(b); c=a[-1]*pow(b[-1],-1,3)%3
        q[k]=c; a=mod3(sub(a,(0,)*k+scale(b,c)))
    assert a==(0,)
    return trim([x if x!=2 else -1 for x in q])
H=mul(mul((0,0,0,1),(1,2,1)),(1,0,1))
patterns=0; max_degree=0; types=Counter()
for bits in product((0,1),repeat=6):
    a,b,c,d,e,f=[(0,1) if x else (1,) for x in bits]
    x=scale(a,2); y=scale(b,2); z=scale(c,2)
    p=sub(add(a,b),d); q=sub(add(a,c),e); r=sub(add(b,c),f)
    G=add(sub(mul(mul(x,y),z),add(add(mul(x,mul(r,r)),mul(y,mul(q,q))),mul(z,mul(p,p)))),scale(mul(mul(p,q),r),2))
    assert mod3(G)!=(0,)
    Q=div3(H,G)
    error=sub(mul(G,Q),H)
    assert all(c%3==0 for c in error)
    R=trim([c//3 for c in error])
    assert sub(sub(mul(G,Q),H),scale(R,3))==(0,)
    max_degree=max(max_degree,len(Q)-1); patterns+=1; types[mod3(G)]+=1

# F9 = F3[i], i^2=-1, encoded a+3b.
def m9(a,b):
    x,y=a%3,a//3; u,v=b%3,b//3
    return (x*u-y*v)%3+3*((x*v+y*u)%3)
def s9(a,b): return (a%3-b%3)%3+3*((a//3-b//3)%3)
points=list(product(range(9),repeat=2)); ns=next(d for d in range(1,9) if d not in {m9(a,a) for a in range(1,9)})
def maximum(adj):
    best=1
    def dfs(P,n):
        nonlocal best
        best=max(best,n)
        while P and n+P.bit_count()>best:
            b=P&-P; i=b.bit_length()-1; P^=b
            dfs(P&adj[i],n+1)
    dfs(adj[0],1)
    return best
res={}
for kind in ('split','anisotropic','rank_one'):
    def norm(x,y):
        if kind=='split': return m9(x,y)
        if kind=='anisotropic': return s9(m9(x,x),m9(ns,m9(y,y)))
        return m9(x,x)
    rows=[[0]*9 for _ in points]
    for i,(x,y) in enumerate(points):
        for j,(u,v) in enumerate(points):
            if i!=j: rows[i][norm(s9(x,u),s9(y,v))]|=1<<j
    h={}
    for ratio in range(2,9):
        m=maximum([r[1]|r[ratio] for r in rows]); h[ratio]=m
        if ratio!=2 and m9(ratio,ratio)!=2: assert m<=3
        if m9(ratio,ratio)==2: assert m<=5
    res[kind]=h
print(json.dumps({'gram_patterns':patterns,'distinct_mod3_polynomials':len(types),'max_quotient_degree':max_degree,'F9_normalized_pair_maxima':res},indent=2))
