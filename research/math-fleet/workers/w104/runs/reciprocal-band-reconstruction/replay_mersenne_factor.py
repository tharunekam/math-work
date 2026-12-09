# Independent direct-discriminant and Mersenne-factor replays.
from math import isqrt, gcd
from itertools import combinations
import sympy as sp
import json
def v2(n): return (n & -n).bit_length()-1
def check(h,c,u,x):
    q=1<<h; k=(h+c)//2; j=h-k; V=1<<j; A=1<<k
    a=3*u*V-x; b=3*u*V+x
    if not (0<a<=b<A and a%2==b%2==1): return None
    s=q*q*a//A; t=q*q*b//A; S=q*q-q+1
    if not (0<s<=t<S): return None
    assert (2*(q+1)*s*t+s+t)%S==0
    assert gcd(2*(q+1)*s+1,S)==1
    return (c,u,x,s,t)
def direct(h):
    out=set(); tests=0
    for c in range(2,min(h-4,16)+1):
        if (h-c)%2: continue
        V=1<<((h-c)//2)
        for u in range(1,(1<<c)//3+1,8):
            if not ((1<<(c+1))<9*u and 3*u<(1<<c)): continue
            tests+=1
            z=u*(9*u-(1<<(c+1)))*V*V+u; x=isqrt(z)
            if x*x==z:
                row=check(h,c,u,x)
                if row: out.add(row)
    return out,tests
def factor(h):
    M=(1<<(h+1))-1; fac=sp.factorint(M)
    assert sp.prod(p**e for p,e in fac.items())==M
    assert all(sp.isprime(p) for p in fac)
    out=set(); tests=0
    primes=list(fac)
    for r in range(len(primes)+1):
      for ps in combinations(primes,r):
        v=int(sp.prod(ps)); N=M//v
        for a0 in sp.divisors(N):
            a=int(a0); b=N//a
            if a>b: break
            tests+=1
            if (a+b)%6: continue
            j=v2(a+b)-1; c=h-2*j
            if not (2<=c<=min(h-4,16) and j>=2): continue
            V=1<<j; w=(a+b)//(6*V)
            assert w%2==1 and a+b==6*w*V
            u=v*w*w; x=v*w*(b-a)//2
            if not (u%8==1 and (1<<(c+1))<9*u and 3*u<(1<<c)): continue
            assert x*x==u*(9*u-(1<<(c+1)))*V*V+u
            row=check(h,c,u,x)
            if row: out.add(row)
    return out,tests,{str(p):int(e) for p,e in fac.items()}
rows=[]
for h in range(6,61):
    d,nd=direct(h); f,nf,fac=factor(h); assert d==f,(h,d,f)
    rows.append({'h':h,'direct_tests':nd,'factor_tests':nf,'factorization':fac,'pairs':[list(map(str,row)) for row in sorted(d)]})
ll=[]
for m in [31,61,89,107,127,521,607,1279,2203,2281,3217,4253,4423,9689]:
    assert all(m%d for d in range(2,isqrt(m)+1))
    M=(1<<m)-1; z=4
    for _ in range(m-2): z=(z*z-2)%M
    assert z==0
    h=m-1; C=(h-8)//3
    ll.append({'m':m,'h':h,'n':6*h,'C':C,'combined_weight_bound':3*h+C+3,'LL_final':z})
res={'range':[6,60],'c_cap':16,'direct_tests':sum(r['direct_tests'] for r in rows),'factor_tests':sum(r['factor_tests'] for r in rows),'pairs':sum(len(r['pairs']) for r in rows),'profiles':rows,'LL':ll}
print(json.dumps(res,indent=2))
