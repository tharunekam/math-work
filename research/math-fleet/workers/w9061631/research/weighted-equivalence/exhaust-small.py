"""Check every ordered three-unit solution for primes 5<p<=401 and its scaled witness."""
from math import gcd, isqrt
from fractions import Fraction
from collections import Counter
import json

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def weighted(n,x,a,b,branch):
    return (n<5*x<=3*n and x%a==x%b==0
            and (a+(1 if branch=="first" else n)*b)%(5*x-n)==0)

counts=Counter()
prime_count=0
max_y=0
for p in range(7,402):
    if not prime(p):
        continue
    prime_count+=1
    solutions=0
    for x in range(p//5+1,3*p//5+1):
        F,D=5*x-p,p*x
        for y in range(max(x,D//F+1),2*D//F+1):
            rem=F*y-D
            if (D*y)%rem:
                continue
            z=D*y//rem
            assert x<=y<=z and Fraction(5,p)==sum(Fraction(1,t) for t in (x,y,z))
            g=gcd(y,z)
            u,v=y//g,z//g
            assert gcd(u,v)==1 and gcd(F,D)==1 and D%(u*v)==0 and (u+v)%F==0
            if u%p==0:
                a,b=v,u//p
                branch="second"
                counts["second_split_u"]+=1
            elif v%p==0:
                a,b=u,v//p
                branch="second"
                counts["second_split_v"]+=1
            else:
                a,b=u,v
                branch="first"
            assert weighted(p,x,a,b,branch)
            for k in (2,7,17):
                assert weighted(k*p,k*x,k*a,k*b if branch=="first" else b,branch)
                counts["scaled_cases"]+=1
            counts[branch]+=1
            max_y=max(max_y,z);solutions+=1
    assert solutions>0
assert sum(Fraction(1,t) for t in (2,3,6))==1
assert not any(weighted(5,x,a,b,j) for x in (2,3)
               for a in range(1,x+1) for b in range(1,x+1) for j in ("first","second"))
print(json.dumps({"largest_prime":401,"primes_checked":prime_count,
                  "ordered_identities":counts["first"]+counts["second"],
                  "largest_denominator":max_y,**counts},indent=2))
