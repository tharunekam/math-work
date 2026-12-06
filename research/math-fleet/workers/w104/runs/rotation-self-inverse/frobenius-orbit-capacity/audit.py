"""Exact arithmetic sieve and independent field-period audit. Requires sympy for profile enumeration."""
from math import gcd,prod
from functools import lru_cache
from itertools import product
from collections import Counter
import json
import sympy as sp

@lru_cache(None)
def divisors(n): return tuple(map(int,sp.divisors(n)))

def fixed(A,B,k):
    q=1<<k
    return (gcd(A,q-1)+gcd(A,q+1)+gcd(B,q-1)+gcd(B,q+1)-2)//2

def profile(n,A,B):
    M=(1<<n)-1
    assert M%A==M%B==0 and gcd(A,B)==1
    J=M//A; S={}; T={}; empty={}
    for k in divisors(n):
        s=fixed(A,B,k)-sum(j*S[j] for j in S if k%j==0)
        t=gcd(J,(1<<k)-1)-sum(j*T[j] for j in T if k%j==0)
        assert s%k==t%k==0 and min(s,t)>=0
        S[k]=s//k; T[k]=t//k
        moved=min(S[k],empty.get(k//2,0)) if k%2==0 else 0
        r=S[k]-moved
        if r>2*T[k]: return False
        empty[k]=T[k]-(r+1)//2
    return True

def mass(n,A,B):
    for k in divisors(n):
        m=(1<<k)-1; a=gcd(A,m); b=gcd(B,m)
        if a*(a+b)>4*m: return False
    return True

def choices(n):
    opts=[]
    for p,e in sp.factorint((1<<n)-1).items():
        o=[(p**i,1) for i in range(1,e+1)]+[(1,p**i) for i in range(1,e+1)]
        if p>3: o.append((1,1))
        opts.append(o)
    for x in product(*opts): yield prod(a for a,b in x),prod(b for a,b in x)

def integer_audit():
    total=Counter()
    for n in range(2,65):
        for A,B in choices(n):
            total['profiles']+=1
            ok=profile(n,A,B); baseline=mass(n,A,B)
            if not ok:
                total['excluded']+=1
                if baseline:
                    total['extra']+=1
                    if all(fixed(A,B,k)<=2*gcd(((1<<n)-1)//A,(1<<k)-1) for k in divisors(n)):
                        total['beyond_fixed_and_mass']+=1
            if ok and not baseline: total['missed_baseline']+=1
    assert total==dict(profiles=456713,excluded=340830,extra=34045,missed_baseline=7194,beyond_fixed_and_mass=294),total
    return dict(total)

def primitive_table(n):
    Q=1<<n; M=Q-1
    for f in range(Q+1,2*Q,2):
        E=[]; v=1
        for _ in range(M):
            E.append(v); v<<=1
            if v&Q: v^=f
            if v==1: break
        if len(E)==M and v==1 and len(set(E))==M: return f,E,{v:i for i,v in enumerate(E)}
    raise AssertionError(n)

def period(i,M,quotient=False):
    j=2*i%M; k=1
    while j!=i and (not quotient or j!=(-i)%M):
        j=2*j%M; k+=1
    return k

def field_audit():
    total=Counter()
    for n in range(2,13):
        Q=1<<n; M=Q-1; f,E,L=primitive_table(n)
        P=[(i,L[1^E[i]]) for i in range(1,(M+1)//2)]
        per=[period(i,M,True) for i,_ in P]; per_y=[period(i,M) for i in range(M)]
        for d in range(1,M):
            if gcd(d,M)!=1: continue
            A=gcd(d-1,M); B=gcd(d+1,M)
            ok=profile(n,A,B)
            S=Counter({1:1}); T=Counter(per_y[i] for i in range(0,M,A))
            D=Counter({0:1}); special=Counter({0:1})
            for (i,l),p in zip(P,per):
                y=(L[1^E[i*d%M]]-d*l)%M
                D[y]+=1
                if (i*d-i)%M and (i*d+i)%M: continue
                S[p]+=1; special[y]+=1
                assert y%A==0 and p%per_y[y]==0
            for k in divisors(n):
                assert fixed(A,B,k)==sum(v for p,v in S.items() if k%p==0)
                assert gcd(M//A,(1<<k)-1)==sum(v for p,v in T.items() if k%p==0)
            assert sum(D.values())==Q//2
            delta=2*max(D.values())
            total['unit_exponents']+=1; total['original_inputs']+=Q; total['special_pairs']+=sum(special.values())
            if not ok:
                assert max(special.values())>=3 and delta>=6
                total['sieve_excluded']+=1
            if delta<=4:
                assert ok
                total['at_most_four']+=1
    assert total==dict(original_inputs=11930744,special_pairs=57344,unit_exponents=5032,at_most_four=793,sieve_excluded=674),total
    return dict(total)

if __name__=='__main__':
    print(json.dumps({'integer':integer_audit(),'field':field_audit()},sort_keys=True))
