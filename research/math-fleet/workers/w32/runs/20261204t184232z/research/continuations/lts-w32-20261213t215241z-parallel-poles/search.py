from itertools import product,combinations
from collections import Counter
from math import gcd,prod
import json

# Gaussian arithmetic with exact integer pairs.
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def norm(a):return a[0]**2+a[1]**2
def gp(xs):
    v=(1,0)
    for x in xs:v=mul(v,x)
    return v

def make(b,T,S):
    gs=[(T+j*S,1) for j in range(1,b+1)]
    ns=list(map(norm,gs))
    if min(ns)<=1 or any(n%2==0 for n in ns) or any(gcd(a,c)>1 for a,c in combinations(ns,2)):return None
    P=prod(ns);ws=[gp(gs[:j]+gs[j+1:]) for j in range(b)]
    A=[];B=[]
    for w in product(range(3),repeat=b):
        if w==(1,)*b:continue
        x=y=0
        for k,(u,v) in zip(w,ws):
            if k==1:x+=u;y+=v
            elif k==2:x-=v;y+=u
        (B if sum(k!=0 for k in w)%2 else A).append((x,y))
    n=(3**b-1)//2
    assert len(A)==len(B)==n and len(set(A+B))==2*n
    if max(map(norm,A+B))>=P:return None
    return A,B,P,ns

def counts(A,B):
    K=set(); pinA=Counter(); pinB=[Counter() for _ in B]
    for x,y in A:
        row=Counter()
        for j,(u,v) in enumerate(B):
            L=(x-u)**2+(y-v)**2
            row[L]+=1;pinB[j][L]+=1
        K.update(row);pinA[max(row.values())]+=1
    pinB=Counter(max(r.values()) for r in pinB)
    assert gcd(*K)==1
    h=0
    for L in sorted(K):h=(1000003*h+L)%((1<<127)-1)
    return len(K),str(h),sorted(pinA.items()),sorted(pinB.items())

def sweep():
    out=[]
    for b in range(3,6):
        generic=(2*7**b-2*(-1)**b-5**b+(-3)**b)//8-2**(b-1)+(b%2)
        rows=[]
        for S in range(2,42,2):
            for T in range(-80,82,2):
                m=make(b,T,S)
                if m is None:continue
                A,B,P,ns=m
                K,h,pa,pb=counts(A,B)
                assert K<=generic
                rows.append([T,S,len(A),K,str(P),ns,h,pa,pb])
        out.append(dict(b=b,generic=generic,valid=len(rows),edges=sum(r[2]**2 for r in rows),extra=sum(r[3]<generic for r in rows),min_K=min((r[3] for r in rows),default=None),rows=rows))
    return out
if __name__=='__main__':print(json.dumps(sweep(),separators=(',',':')))
