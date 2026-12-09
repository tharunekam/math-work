"""Verify the 17 normalized conductors and construct explicit large-index divisor examples."""
from collections import deque
from fractions import Fraction
from math import gcd,isqrt,prod
import json

def is_prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def prime_factors(n):
    ans=[]
    p=2
    while p*p<=n:
        while n%p==0:
            ans.append(p)
            n//=p
        p+=1
    if n>1: ans.append(n)
    return ans

def explore(d):
    units=[i for i in range(d) if gcd(i,d)==1]
    one=1<<units.index(1)
    forbidden=1<<units.index(d-1)
    target=pow(5,-1,d)
    start=(one,1)
    best={start:0}
    queue=deque([start])
    while queue:
        s,t=queue.popleft()
        current=best[s,t]
        for g in units:
            if g==1: continue
            extended=s
            for i,a in enumerate(units):
                if s>>i&1:
                    extended |= 1<<units.index(a*g%d)
            if extended&forbidden: continue
            # At d=9,14 states with nontrivial stable subgroup can repeat
            # nonidentity factors, but cannot have a descendant of total
            # target (as certified directly by enumerating their cosets).
            stable={z for z in units if all(not (extended>>j&1) or extended>>units.index(z*u%d)&1 for j,u in enumerate(units))}
            # Stabilizer containment propagates. Any nontrivial subgroup
            # that could occur at an admissible final state must lie in
            # the odd-order index-two subgroup. Then target and -1 lie in
            # the same missing coset, so that final state cannot exist.
            if len(stable)>1:
                assert d in (9,14) and len(stable)==3
                assert target not in stable and d-1 not in stable
                continue
            assert extended!=s
            nxt=(extended,t*g%d)
            if current+1>best.get(nxt,-1):
                best[nxt]=current+1
                queue.append(nxt)
    final=[v for (s,t),v in best.items() if t==target]
    limit=max(final)
    assert limit==len(units)-3
    return {"modulus":d,"unit_order":len(units),"cofactor_class":target,
            "missing":[d-1,-target%d],"outside_max":limit,"search_states":len(best)}

base=278460
bank=[d for d in range(1,base+1) if base%d==0 and d%5==4]
assert len(bank)==17
local=[explore(d) for d in [9,14,34]]
dimension=1+sum((1-Fraction(1, ({9:6,14:6,34:16}.get(d,2)))) for d in bank)
assert dimension==Fraction(509,48)
def example(u,v):
    assert is_prime(u) and is_prime(v) and u!=v and u%20==v%20==7
    d=u*v
    odd=prime_factors((u-1)//2)+prime_factors((v-1)//2)
    w=[next(a for a in range(t) if a*a%t==t-5) for t in (u,v)]
    return {"prime_factors":[u,v],"modulus":d,"odd_group_order_factors":odd,
            "square_roots_of_minus_5":w,"minimum_stabilizer_index":min(odd),
            "sieve_gain_at_least":str(1-Fraction(1,min(odd)))}
examples=[example(47,107),example(167,227)]
# Deterministic first two 7-mod-20 primes whose odd group orders are free
# of factors at most B. This search is finite evidence only.
for B in [1000,10000]:
    first=[]
    for u in range(7,2000000,20):
        if is_prime(u) and min(prime_factors((u-1)//2))>B:
            first.append(u)
            if len(first)==2:break
    examples.append(example(*first))
print(json.dumps({"conductor":base,"exact_divisors":bank,"normalized_subgroup_search":local,
    "prime_logarithmic_exponent":str(dimension),"loglog_exponent":sum(t["outside_max"] for t in local),
    "engineered_divisors":examples},indent=2))
