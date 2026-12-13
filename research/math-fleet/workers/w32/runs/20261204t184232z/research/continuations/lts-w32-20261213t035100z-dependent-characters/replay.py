"""Independent expanded-radical replay; no floating-point distances."""
from itertools import product
from collections import Counter
from math import prod, isqrt
import json

POOLS = [[(2,1),(3,2),(6,1),(10,1),(14,1),(16,1)],
         [(2,1),(10,1),(14,1),(16,1),(20,1),(25,2)]]

def mul(z,w):
    a,b=z; c,d=w
    return (a*c-b*d,a*d+b*c)

def clouds(d,kind):
    D=2**d
    A=[]; B=[]
    if kind=='cube':
        for v in product((0,1),repeat=D):
            (B if sum(v)%2 else A).append(v)
    else:
        alphabet=[(1,0),(0,1),(1,1)]+([(1,-1)] if kind=='signed' else [])
        # First coordinate is least significant, matching the removed singleton.
        for rev in product(alphabet,repeat=d):
            fs=rev[::-1]
            v=tuple(prod(fs[j][s>>j&1] for j in range(d)) for s in range(D))
            (B if sum(a!=0 and b!=0 for a,b in fs)%2 else A).append(v)
        if kind=='face': A.pop(0)
    assert len(A)==len(B) and len(set(A+B))==len(A)+len(B)
    return A,B

def test(d,kind,pool):
    A,B=clouds(d,kind); D=2**d; pi=POOLS[pool][:d]; ps=[a*a+b*b for a,b in pi]
    assert len(set(ps))==d and all(p%4==1 and all(p%k for k in range(2,isqrt(p)+1)) for p in ps)
    P=prod(ps); pp=[]; gs=[]
    for s in range(D):
        g=(1,0); p=1
        for j,(a,b) in enumerate(pi):
            if s>>j&1: g=mul(g,(a,b));p*=ps[j]
        pp.append(p);gs.append(tuple(x*(P//p) for x in g))
    # P*u_s = gs[s]*sqrt(pp[s]); sqrt(pp[s])*sqrt(pp[t])=pp[s&t]*sqrt(pp[s^t]).
    W=[[((gs[s][0]*gs[t][0]+gs[s][1]*gs[t][1])*pp[s&t]) for t in range(D)] for s in range(D)]
    exps=[tuple(s>>j&1 for j in range(d)) for s in range(D)]
    shifts=[[tuple(a-b for a,b in zip(exps[s],exps[t])) for t in range(D)] for s in range(D)]
    actual=set();formal=set();control=set();link={};back=[Counter() for _ in B]
    maxA=largeA=pinnedA=0
    for a in A:
        pin=Counter()
        for bi,b in enumerate(B):
            v={s:x-y for s,(x,y) in enumerate(zip(a,b)) if x!=y}
            assert v
            L=[0]*D; H=Counter(); C=[]
            for s,x in v.items():
                for t,y in v.items():
                    L[s^t]+=x*y*W[s][t];H[shifts[s][t]]+=x*y
                    if s<t: C.append((s,t,x*y))
            # The integer coefficient normalization agrees with the reciprocal-radical basis.
            for s,z in enumerate(L): assert z%(P*P//pp[s])==0
            l=tuple(L);h=tuple(sorted((e,c) for e,c in H.items() if c));c=(sum(x*x for x in v.values()),tuple(C))
            actual.add(l);formal.add(h);control.add(c)
            assert link.setdefault(h,l)==l
            pin[l]+=1;back[bi][l]+=1
        m=max(pin.values());maxA=max(maxA,m);largeA+=m>=3;pinnedA+=len(pin)
    maxB=max(max(q.values()) for q in back);largeB=sum(max(q.values())>=3 for q in back);pinnedB=sum(map(len,back))
    n=len(A);K=len(actual)
    if kind=='face': assert len(formal)==8**(d-1)-(d-2)*2**(d-1)-1
    return dict(d=d,kind=kind,pool=pool,primes=ps,n=n,edges=n*n,K=K,formal=len(formal),control=len(control),maxA=maxA,maxB=maxB,largeA=largeA,largeB=largeB,pinnedA=pinnedA,pinnedB=pinnedB)

def main():
    cases=[(d,'cube',p) for d in range(1,4) for p in range(2)]+[(d,'face',p) for d in range(2,6) for p in range(2)]+[(d,'signed',p) for d in range(2,5) for p in range(2)]
    print(json.dumps([test(*c) for c in cases],indent=2))

if __name__=='__main__': main()
