# Portable version of the local sharp stress-example search.
# The fully squarefree-pin restrictions in the initial bounded search returned
# no witness; allowing arbitrary pin norms gives the sharp example below.
from itertools import product
from math import gcd
from sympy import factorint

def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def conj(a):return a[0],-a[1]
def norm(a):return a[0]**2+a[1]**2
def sf(a):
    q=norm(a)
    return q>1 and q%2==1 and gcd(*a)==1 and all(v==1 for v in factorint(q).values())

W={}
for w in product(range(-8,9),repeat=2):
    if norm(w)>1:W.setdefault(norm(w),[]).append(w)
for x in range(3,300,2):
    for y in range(2,100,2):
        b=(x,y); Q=norm(b)
        if not sf(b):continue
        pairs=[]
        for k,ws in W.items():
            for w in ws:
                a=sub(mul(w,conj(b)),b);P=norm(a)
                if a[0]<=0 or gcd(P,Q)>1:continue
                for v in ws:
                    if v==w:continue
                    zz=add(a,mul(v,conj(a)))
                    if any(t%(k-1) for t in zz):continue
                    c=tuple(t//(k-1) for t in zz)
                    if c[0]<=0 or not sf(c) or norm(c)==Q or gcd(norm(c),P)>1:continue
                    if norm(add(a,c))!=k*norm(c):continue
                    pairs.append((a,c,w,v,k))
        for i,p in enumerate(pairs):
            for q in pairs[i+1:]:
                if norm(sub(p[0],q[0]))==Q and p[0]!=q[0] and p[1]!=q[1] and norm(p[1])!=norm(q[1]) and gcd(norm(p[1]),norm(q[1]))==1 and gcd(Q,norm(p[1])*norm(q[1]))==1:
                    print('b',b,Q,'pairs',p,q,'secant',norm(sub(p[0],q[0])))
                    raise SystemExit
