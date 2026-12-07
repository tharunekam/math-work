"""Replay the 78-percent algebraic/constant-divisor construction on the 720 stripe."""
from fractions import Fraction
from itertools import combinations
import json
from math import gcd,lcm,prod
from pathlib import Path

from stripe_720_cube_stationary import primitive_order, small_primes


def combine(a,n,b,m):
    g=gcd(n,m)
    if (b-a)%g:
        return None
    m1=m//g
    j=0 if m1==1 else ((b-a)//g)*pow(n//g,-1,m1)%m1
    c=a+n*j
    assert c%n==a%n and c%m==b%m
    return c,lcm(n,m)


def main():
    z=json.loads(Path(__file__).with_name("stripe-720-multiple-power-optimum.json").read_text())
    qs=[3]+[p for p in small_primes(z["prime_cutoff"]) if p>=7]
    E=prod(qs)
    assert qs==z["degree_primes"] and str(E)==z["degree"] and len(qs)==667
    y,N=int(z["root"]),int(z["modulus"])
    assert 298801<y<N and y%6==1
    assert N==6*prod(p for p,h,s,n,k,r in z["rows"])
    classes=[(0,3)]
    for p,h,s,n,k,r in z["rows"]:
        assert pow(3,720,p)==1 and y%p==r
        assert primitive_order(8,p)==h and primitive_order(2,p)==n
        assert (3*s+1)%n==k and (pow(2,k,p)*pow(y,E,p)+1)%p==0
        classes.append((k,n))
    def ordinary_missing(d):
        result=Fraction(0)
        for size in range(len(classes)+1):
            for snap in combinations(classes,size):
                current=(0,d)
                for a,n in snap:
                    current=combine(*current,a,n)
                    if current is None:
                        break
                if current:
                    result+=Fraction((-1)**size,current[1])
        return result
    assert ordinary_missing(1)==1-Fraction(36877693,47990600)
    specials=[7,59,83]
    horizontal=lcm(*(n for a,n in classes))
    assert [p for p in qs if p!=3 and horizontal%p==0]==specials
    assert all(gcd(p,720)==1 for p in qs if p!=3)
    measured=dict(z["special_gaps"])
    misses=Fraction(0)
    for size in range(4):
        for items in combinations(specials,size):
            d=prod(items)
            w=ordinary_missing(d)
            assert str(w)==measured[d]
            # The independent vertical coordinate t must also be divisible by d.
            misses+=(-1)**size*w/d
    assert str(misses)==z["special_missing"]
    independent=prod(Fraction(q*q-1,q*q) for q in qs if q!=3 and q not in specials)
    assert str(independent)==z["independent_factor"]
    missed=misses*independent
    assert str(missed)==z["final_missing"] and str(1-missed)==z["coverage"]
    assert 1-missed>Fraction(78,100)
    print("Entire 720-stripe coverage from constant divisors and odd powers:",float(1-missed))
    print("Number of odd prime exponents:",len(qs))


if __name__=="__main__":
    main()
