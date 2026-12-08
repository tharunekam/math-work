from math import gcd,isqrt,prod
from collections import defaultdict
from itertools import product
import json
W=360360; L=2*W; J=24
def prime(p): return p>=2 and all(p%k for k in range(2,isqrt(p)+1))
P=[k+1 for k in range(1,L+1) if L%k==0 and k+1>13 and prime(k+1)]
S=[p for p in P if p<=J]; A=[p for p in P if p>J]
def tau(n): return sum(1+(k*k!=n) for k in range(1,isqrt(n)+1) if n%k==0)
C=[((j+2)//(2*tau(gcd(W,j)))).bit_length()-1 for j in range(1,J+1)]
# Coefficient polynomial: each large prime has p-25 outside residues, one per hit.
from math import factorial
coef=[1]
for p in A:
    nxt=[0]*(len(coef)+1)
    for k,w in enumerate(coef):nxt[k]+=w*(p-25);nxt[k+1]+=w
    coef=nxt
fac=[factorial(k) for k in range(len(A)+1)]
weights=[w*fac[k] for k,w in enumerate(coef)]
def profiles():
    for t in product(*(range(c+1) for c in C)):
        a=list(t); k=sum(a); den=prod(fac[v] for v in a)
        yield a,-1,weights[k]//den
        for j,c in enumerate(C):
            if a[j]==c:
                a[j]+=1
                yield a,j,weights[k+1]//(den*(c+1))
                a[j]-=1
# Each small residue tuple gets one bit. All four possible configurations (zero or one small present).
xs=list(product(*(range(1,p) for p in S))); full=(1<<len(xs))-1
mask=[[[0 for k in range(6)] for j in range(J)] for s in range(4)]
for i,x in enumerate(xs):
    for state in range(4):
        for j in range(J):
            h=sum((v-1-int(state==k+1)-(j+1))%p==0 for k,(p,v) in enumerate(zip(S,x)))
            for m in range(C[j]-h+1):mask[state][j][m]|=1<<i
# For large state counts a_j, take union over four small configs with no large present,
# and all choices of moving one existing large hit left (small all absent).
# Prefix/suffix bitset products allow O(J) queries for adjacent repairs.
ans=0; normal_weight=0; excess_weight=0
nprofiles=0
for a,ex,w in profiles():
    nprofiles+=1
    b=0
    if ex<0:
        for state in range(1,4):
            v=full
            for j,k in enumerate(a):
                v &= mask[state][j][k]
                if not v:break
            b|=v
    # all absent and possible repairs; a_j=0 cannot move a prime at j.
    ms=mask[0]; pre=[full]
    for j,k in enumerate(a):pre.append(pre[-1]&ms[j][k])
    b|=pre[-1]
    suf=[full]*(J+1)
    for j in range(J-1,-1,-1):suf[j]=suf[j+1]&ms[j][a[j]]
    for j,k in enumerate(a):
        if not k or (ex>=0 and j!=ex):continue
        v=ms[j][k-1]&suf[j+1]
        if j: v &= pre[j-1]&ms[j-1][a[j-1]+1]
        b|=v
    z=w*b.bit_count(); ans+=z
    if ex<0:normal_weight+=z
    else:excess_weight+=z
T=prod(p-1 for p in P)
print(json.dumps(dict(P=P,capacities=C,profiles=nprofiles,small_tuples=len(xs),total=str(T),survivors=str(ans),normal=str(normal_weight),excess=str(excess_weight),excluded=str(T-ans)),sort_keys=True))
