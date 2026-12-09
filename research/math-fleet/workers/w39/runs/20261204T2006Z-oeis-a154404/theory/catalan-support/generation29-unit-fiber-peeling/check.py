"""Finite regression of unit-fiber peeling and the one-hit refinement.
Proof does not rely on the range of this test. Python 3, no dependencies.
"""
from collections import Counter
from math import gcd, lcm, isqrt
import json

def primes(n):
    return [p for p in range(3,n+1,2) if all(p%d for d in range(2,isqrt(p)+1))]

def cycle(p):
    a,b=0,1; f=[]
    while True:
        f.append(a); a,b=b,(a+b)%p
        if (a,b)==(0,1): return f

def odd_factors(n):
    return [q for q in primes(n) if n%q==0]

stats=Counter(); examples=[]; strengthened=[]
for p in primes(401):
    f=cycle(p); P=len(f)
    for m in (1,2,3,6):
        Q=P//gcd(P,m)
        for ell in odd_factors(Q):
            L=lcm(6,Q//ell)
            if L%Q==0: continue
            assert (ell*L)%Q==0
            T=ell*L; N=ell if L%ell==0 else ell-1
            refined=1 if p==5 or (4*ell)%Q!=0 else 2
            stats['local_cases']+=1
            stats['one_hit_cases']+=(refined==1)
            actual=0
            for u in range(L):
                if gcd(u,L)!=1: continue
                vals=[f[m*(u+j*L)%P] for j in range(ell) if gcd(u+j*L,T)==1]
                assert len(vals)==N
                c=Counter(vals); bound=max((v for a,v in c.items() if a),default=0)
                assert bound<=refined,(p,m,P,Q,ell,u,c)
                stats['unit_fibers']+=1
                stats['unit_samples']+=len(vals)
                actual=max(actual,bound)
            if refined==1 and ell>=3 and Q% (ell*ell)==0:
                strengthened.append([p,m,P,Q,ell,N,actual])
            if refined==2 and actual==2 and len(examples)<6: examples.append([p,m,P,Q,ell,N])
# Exhaust every nonzero residue assignment in a genuine two-prime group at ell=3.
# Check a small explicit group sharing an odd factor at exponent >=2.
pairs=[]
for p in primes(151):
    P=len(cycle(p))
    if P%9==0: pairs.append((p,P))
# Pick a pair with same 3-adic exponent, manageable common period, and m=1,2.
for i,(p,P) in enumerate(pairs):
    for q,S in pairs[i+1:]:
        T=lcm(6,P,S); L=T//3
        if L%6 or L%P==0 or L%S==0 or T>1000: continue
        fp,fq=cycle(p),cycle(q)
        for m in (1,2):
            for u in range(L):
                if gcd(u,L)!=1: continue
                a=[fp[m*(u+j*L)%P] for j in range(3)]
                b=[fq[m*(u+j*L)%S] for j in range(3)]
                assert len(set(a))==3 and len(set(b))==3
                # All possible nonzero target residues, even outside the hit lists.
                for ap in range(1,p):
                    for aq in range(1,q):
                        assert any(x!=ap and y!=aq for x,y in zip(a,b))
                        stats['two_prime_target_fibers']+=1
        result_pair=[p,q,P,S,T,L]
        break
    else: continue
    break
else: raise AssertionError('no example')
S=[5,7,11,23,31,41,61,101,151,3001,1087,4481,17,19]
Z=[3,47,107,181,541,1103,1601,2161,2207,2521,3041,12301,18451,103681,109441]
assert len(set(S+Z))==29
assert all(all(p%d for d in range(2,isqrt(p)+1)) for p in S+Z)
periods={p:len(cycle(p)) for p in S}
ranks={}
for p in Z:
    f=cycle(p);ranks[p]=next((i for i in range(1,len(f)) if f[i]==0),len(f))
old=periods|ranks; T=lcm(6,*old.values());assert T==28800
old_cost={}
for ell in (2,3,5):
    G=[p for p,Q in old.items() if (T//ell)%Q]
    old_cost[ell]=sum(1 if ell==2 or p in Z else 2 for p in G)
    assert old_cost[ell]>=ell
T=lcm(6,*periods.values());G=[p for p,Q in periods.items() if (T//3)%Q]
assert set(G)=={17,19} and len(S)-len(G)==12
assert all(sum(1 if p==5 or 12%(periods[p]//gcd(periods[p],m)) else 2 for p in G)==2 for m in (1,2))
print(json.dumps({'stats':dict(stats),'one_hit_high_power_examples':strengthened[:12], 'sharp_two_hit_examples':examples,'two_prime_group':result_pair,'example_old_costs':old_cost,'example_new_core':len(S)-len(G)},indent=2))
