from math import gcd,isqrt,prod,factorial
from itertools import product
import json
W=360360; L=2*W; Q=64*27*25*49*121*169; J=24

def prime(n): return n>=2 and all(n%k for k in range(2,isqrt(n)+1))
def tau(n): return sum(1+(k*k!=n) for k in range(1,isqrt(n)+1) if n%k==0)
P=[k+1 for k in range(1,L+1) if L%k==0 and k+1>13 and prime(k+1)]
S=[p for p in P if p<=J]; A=[p for p in P if p>J]
def caps(g): return tuple(((j+2)//(2*tau(g[j-1]))).bit_length()-1 for j in range(1,J+1))
C0=caps([gcd(W,j) for j in range(1,J+1)])
# Exact capacities depend only on E mod 25 and 49, after the fixed 16 lift.
patterns={}
for e5,e7 in product(range(0,25,5),range(0,49,7)):
    c=list(C0); c[15]=0
    if e5==15:c[14]=0
    for j in (7,14,21):
        if e7==j:c[j-1]=0
    c=tuple(c); patterns[c]=patterns.get(c,0)+1
# The other lifted prime components cannot alter a capacity. Verify all 60060 CRT lifts directly.
observed={}
for e in range(0,Q,L):
    c=caps([gcd(Q,e-j) for j in range(1,J+1)])
    predicted=list(C0); predicted[15]=0
    if e%25==15:predicted[14]=0
    for j in (7,14,21):
        if e%49==j:predicted[j-1]=0
    assert c==tuple(predicted)
    observed[c]=observed.get(c,0)+1
assert observed=={c:m*(Q//L//35) for c,m in patterns.items()}
coef=[1]
for p in A:
    nxt=[0]*(len(coef)+1)
    for k,w in enumerate(coef):nxt[k]+=w*(p-25);nxt[k+1]+=w
    coef=nxt
fac=[factorial(k) for k in range(len(A)+1)]
weights=[w*fac[k] for k,w in enumerate(coef)]
xs=list(product(*(range(1,p) for p in S))); full=(1<<len(xs))-1
# Four small-base assignments; compute masks once for maximum capacities then reuse.
def count(C):
    mask=[[[0 for k in range(6)] for j in range(J)] for s in range(4)]
    for i,x in enumerate(xs):
        for state in range(4):
            for j in range(J):
                h=sum((v-1-int(state==k+1)-(j+1))%p==0 for k,(p,v) in enumerate(zip(S,x)))
                for m in range(C[j]-h+1):mask[state][j][m]|=1<<i
    def profiles():
        for t in product(*(range(c+1) for c in C)):
            a=list(t); k=sum(a); den=prod(fac[v] for v in a)
            yield a,-1,weights[k]//den
            for j,c in enumerate(C):
                if a[j]==c:
                    a[j]+=1
                    yield a,j,weights[k+1]//(den*(c+1))
                    a[j]-=1
    ans=normal=excess=nprofiles=0
    for a,ex,w in profiles():
        nprofiles+=1;b=0
        if ex<0:
            for state in range(1,4):
                v=full
                for j,k in enumerate(a):
                    v &= mask[state][j][k]
                    if not v:break
                b|=v
        ms=mask[0]; pre=[full]
        for j,k in enumerate(a):pre.append(pre[-1]&ms[j][k])
        b|=pre[-1];suf=[full]*(J+1)
        for j in range(J-1,-1,-1):suf[j]=suf[j+1]&ms[j][a[j]]
        for j,k in enumerate(a):
            if not k or (ex>=0 and j!=ex):continue
            v=ms[j][k-1]&suf[j+1]
            if j:v &= pre[j-1]&ms[j-1][a[j-1]+1]
            b|=v
        z=w*b.bit_count();ans+=z
        if ex<0:normal+=z
        else:excess+=z
    return dict(survivors=str(ans),normal=str(normal),excess=str(excess),profiles=nprofiles)
rows=[]
for c,m in sorted(patterns.items()):
    rows.append(dict(capacities=list(c),multiplicity=m,**count(c)))
base=count(C0); T=prod(p-1 for p in P); weighted=sum(row['multiplicity']*int(row['survivors']) for row in rows)
print(json.dumps(dict(Q=Q,L=L,lifts=Q//L,base=base,total=str(T),weighted_survivors=str(weighted),weighted_total=str(35*T),rows=rows),sort_keys=True))
