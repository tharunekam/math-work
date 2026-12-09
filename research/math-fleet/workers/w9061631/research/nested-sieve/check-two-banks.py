"""Check true positive divisors, stabilizers and disjoint roots in both nested clauses."""
from math import gcd, isqrt
from collections import Counter
import json

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def factors(n):
    xs=[]
    v=n
    r=2
    while r*r<=v:
        while v%r==0:
            xs.append(r)
            v//=r
        r+=1
    if v>1:
        xs.append(v)
    return xs

def divisors(xs):
    ds={1}
    for x in xs:
        ds |= {d*x for d in ds}
    return ds

D=[5*j-1 for j in range(1,13)]
pending=[0]*12
first_checks=0
reverse_checks=0
zeroed=0
for n in range(1,5001):
    alive=True
    for s in range(1,13):
        m=5*s
        all_factors=factors(s*n+1)
        unit_factors=[r for r in all_factors if r!=5]
        units=[r for r in range(m) if gcd(r,m)==1]
        residues={d%m for d in divisors(unit_factors)}
        direct=any((d+1)%m==0 for d in divisors(all_factors))
        assert direct==(m-1 in residues)
        first_checks+=1
        if not direct:
            H={r for r in residues if all(r*u%m in residues for u in residues)}
            assert len(units)%len(H)==0
            index=len(units)//len(H)
            assert index>=2 and sum(r%m not in H for r in unit_factors)<=index-2
        alive &= not direct
        pending[s-1]+=alive
    if not prime(n) or n%5!=1:continue
    for d in D:
        if gcd(n,d)!=1:continue
        y=(n+d)//5
        f=factors(y)
        A={s%d for s in divisors(f)}
        c=(-pow(n,-1,d))%d
        direct=any((s*n+1)%d==0 and (n+d)%(5*s)==0 for s in divisors(f))
        assert direct==(c in A)
        reverse_checks+=1
        zeroed+=int(direct)
roots=0
for q in range(709,5001):
    if not prime(q):continue
    first={(-pow(s,-1,q))%q for s in range(1,13)}
    reverse={(-d)%q for d in D}
    assert len(first)==len(reverse)==12 and first.isdisjoint(reverse) and 0 not in (first|reverse)
    roots+=1
print(json.dumps({'first_all_integer_bound':5000,'first_divisor_tests':first_checks,
    'survivors_after_first_s_through_j':pending,'reverse_prime_divisor_tests':reverse_checks,
    'reverse_discharges':zeroed,'sieving_primes_with_24_distinct_roots':roots,
    'nominal_roots_replayed':24*roots},indent=2))
