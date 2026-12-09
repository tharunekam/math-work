"""Enumerate the ordered decompositions independently by denominator and by divisors.
Every accepted row is reconstructed twice from integer arithmetic."""
from math import isqrt
import hashlib,json
from fractions import Fraction

def prime(n): return n>1 and all(n%d for d in range(2,isqrt(n)+1))
def divisors(n):
    factors=[]
    d=2
    while d*d<=n:
        e=0
        while n%d==0: n//=d;e+=1
        if e: factors.append((d,e))
        d+=1
    if n>1:factors.append((n,1))
    out=[1]
    for p,e in factors: out=[v*p**i for v in out for i in range(e+1)]
    return out
primes=first=second=count=0
gap=(100,1,None)
allrows=hashlib.sha256()
for p in range(7,1001):
    if not prime(p):continue
    primes+=1
    for x in range(p//5+1,3*p//5+1):
        F=5*x-p
        conventional=[]
        for y in range(max(x,p*x//F+1),2*p*x//F+1):
            v=F*y-p*x
            if (p*x*y)%v:continue
            z=p*x*y//v
            assert z>=y and z%p==0 and 5*x*y*z==p*(y*z+x*z+x*y)
            if y%p:
                assert p*y<=x*z and 5*y<=3*z
                if z*gap[1]<gap[0]*y: gap=(z,y,[p,x,y,z])
                first+=1
            else:second+=1
            conventional.append((y,z))
        paired=[]
        for b in divisors(p*x*x):
            a=p*x*x//b
            if (p*x+a)%F or (x+b)%F or x*F>p*x+a or a>p*b:continue
            y=(p*x+a)//F
            t=(x+b)//F
            paired.append((y,p*t))
        assert sorted(conventional)==sorted(paired),(p,x,conventional,paired)
        for y,z in sorted(paired):
            count+=1;allrows.update(f"{p},{x},{y},{z}\n".encode())
print(json.dumps({"max_prime_tested":997,"primes":primes,"sorted_solutions":count,
                  "only_last_denominator_multiple":first,"both_last_denominators_multiples":second,
                  "smallest_last_middle_ratio_where_only_last_multiple":str(Fraction(gap[0],gap[1])),
                  "ratio_witness":gap[2],"quadruple_rows_SHA256":allrows.hexdigest()},indent=2))
