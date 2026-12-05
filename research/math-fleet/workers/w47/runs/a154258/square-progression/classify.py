"""Exact obstructions and explicit witnesses for prime plus a squared Fibonacci number."""
from math import gcd, isqrt
import json

def prime_divisors(n):
    ps=[]
    for p in range(2,isqrt(n)+1):
        if n%p==0:
            ps.append(p)
            while n%p==0:
                n//=p
    if n>1:
        ps.append(n)
    return ps

def missing(m):
    factors=prime_divisors(m)
    units={i for i in range(m) if gcd(i,m)==1}
    candidates=set(range(m))
    a,b=0,1%m
    terms=0
    while True:
        square=a*a%m
        candidates={r for r in candidates if (r-square)%m not in units
                    and all((r-square-p)%m for p in factors)}
        a,b=b,(a+b)%m
        terms+=1
        if not candidates or (a,b)==(0,1%m):
            return sorted(candidates),terms

def finite_witnesses(m,ps,squares):
    residues={p%m for p in ps}
    covered=set()
    for t,z in enumerate(squares,2):
        covered.update((z+v)%m for v in residues)
        if len(covered)==m:
            return t
    raise ValueError(f"actual witness absent for step {m}")

if __name__=="__main__":
    # All primes are independently characterized by trial division.
    ps=[p for p in range(2,16385) if all(p%q for q in range(2,isqrt(p)+1))]
    a,b=1,2
    squares=[]
    for t in range(2,73):
        squares.append(a*a)
        a,b=b,a+b
    highest=max(finite_witnesses(m,ps,squares) for m in range(1,966))
    obstructions={}
    for m in range(1,4936):
        bad,_=missing(m)
        if bad:
            obstructions[str(m)]=bad
    assert min(map(int,obstructions))==966
    assert obstructions['966']==[142,427,667,855,952]
    print(json.dumps({'maximum_index_in_explicit_smaller_step_witnesses':highest,
        'maximum_prime_in_supply':max(ps),'all_residues_checked_below_966':sum(range(1,966)),
        'upper_step':4935,'all_empty_classes':obstructions},indent=2))
