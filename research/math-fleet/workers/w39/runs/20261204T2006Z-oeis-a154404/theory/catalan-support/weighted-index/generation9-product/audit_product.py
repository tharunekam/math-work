#!/usr/bin/env python3
"""Exact, standard-library audit of the product-budget wheel certificate.
No solver, floats, or primality oracle is used.
"""
import math, json, sys
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict
from pathlib import Path

@lru_cache(None)
def fib(n):
    if not n:return 0,1
    a,b=fib(n//2);c=a*(2*b-a);d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)

def sieve(n):
    s=bytearray(b'\x01')*(n+1);s[0:2]=b'\0\0'
    for p in range(2,math.isqrt(n)+1):
        if s[p]:s[p*p:n+1:p]=b'\0'*((n-p*p)//p+1)
    return [p for p in range(2,n+1) if s[p]]

def audit(d):
    B,D,L,bits,t=d['B'],d['D'],d['L'],d['bits'],d['target_parity']
    assert all(type(x)==int for x in [B,D,L,bits,t]) and B>0 and B%6==0 and D>=20 and D%2==0 and L>=5 and t in (0,1)
    w=d['weights'];assert len(w)==B and all(type(x)==int and x>=0 for x in w)
    W=sum(w);assert W>0
    lam=Q(d['lambda_num'],d['lambda_den']);assert lam>0
    scale=d['cost_scale'];assert type(scale)==int and scale>0
    def cost(p):return Q((p**scale).bit_length()-1,scale)
    opposite=sum(x for i,x in enumerate(w) if (i%3!=0)!=bool(t))
    necessary=1+Q(2*opposite,W)
    @lru_cache(None)
    def marginal(g):
        m=[0]*g
        for i,x in enumerate(w):m[i%g]+=x
        return m
    @lru_cache(None)
    def period_bound(P):
        g=math.gcd(B,P);m=marginal(g);a=b=0
        # Independent direct scan of all states of a hypothetical period.
        for i in range(P):
            x=m[i%g]
            if i%2:b=max(b,x+m[(-i)%g])
            else:a=max(a,x+(m[(P//2-i)%g] if P%4==0 else 0))
        return Q(g*(a+b),P*W)
    primes=sieve(L);G=[0]+[math.gcd(fib(i)[0],fib(i)[1]-1) for i in range(1,D+1)]
    older=1;known=[];slots=0;excess=Q(0);positive=[]
    for P in range(1,D+1):
        n=G[P]
        while (g:=math.gcd(n,older))>1:n//=g
        older*=G[P]
        if P%2:
            assert n>0 and n&(n-1)==0
            continue
        for p in primes:
            if n==1:break
            if n%p:continue
            while n%p==0:n//=p
            if p==2:continue
            known.append(p);g=math.gcd(B,P);m=marginal(g);counts=defaultdict(int);a,b=0,1
            for i in range(P):
                counts[a]+=m[i%g];a,b=b,(a+b)%p
                assert i==P-1 or (a,b)!=(0,1)
            assert (a,b)==(0,1)
            y=Q(g*max(counts.values()),P*W)
            v=max(Q(0),y-lam*cost(p));excess+=v
            if v:positive.append((p,P,str(v)))
        assert all(n%p for p in primes)
        u=0;prod=L+1
        while prod<=n:u+=1;prod*=L+1
        slots+=u
        if u:
            v=max(Q(0),period_bound(P)-lam*cost(L+1));excess+=u*v
            if v:positive.append(('unknown',P,u,str(v)))
    assert 5 in known and len(set(known))==len(known)
    # For every P>D and odd p of exact period P, p>=P/2-1.
    # Scan until a monotone elementary bound covers all larger P.
    crude=2*B*(max(w[::2])+max(w[1::2]));P=D+2
    while True:
        c=lam*cost(P//2-1)
        if Q(crude,P*W)<=c:break
        assert period_bound(P)<=c,(P,period_bound(P),c)
        P+=2
        assert P<=1000000
    upper=lam*bits+excess
    assert upper<necessary,(upper,necessary)
    return {'target_parity':t,'bits':bits,'B':B,'D':D,'L':L,'total_weight':W,'opposite_mass':str(Q(opposite,W)),'lambda':str(lam),'known_odd_primes':len(known),'unknown_slots':slots,'positive_excess_terms':len(positive),'positive_terms':positive,'tail_monotone_from':P,'necessary':str(necessary),'excess':str(excess),'upper':str(upper),'strict_margin':str(necessary-upper),'maximum_budget_strictly_below':str((necessary-excess)/lam)}

def read(p):
    raw=Path(p).read_bytes()
    if p.endswith('.b64'):
        import base64,zlib
        raw=zlib.decompress(base64.b64decode(raw))
    return json.loads(raw)

if __name__=='__main__':
    rows=[]
    for p in sys.argv[1:]:
        data=read(p)
        for d in data if isinstance(data,list) else [data]:rows.append(audit(d))
    print(json.dumps(rows,indent=2,sort_keys=True))
