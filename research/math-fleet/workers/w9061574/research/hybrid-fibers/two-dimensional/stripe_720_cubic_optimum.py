"""Certify an explicitly optimal small stationary cubic progression on the 720 stripe."""
from fractions import Fraction
from itertools import product
import json
from math import gcd,lcm,prod
from pathlib import Path

from stripe_720_cube_stationary import main as verify_prime_pool, primitive_order


def main():
    verify_prime_pool()
    file=Path(__file__).with_name("stripe-720-cubic-optimum.json")
    z=json.loads(file.read_text())
    rows=z["phases"]
    assert [p for p,h,s,x in rows]==[5,11,17,31,41,1181,176401,298801]
    x,N=int(z["x"]),int(z["N"])
    assert x>max(p for p,h,s,r in rows) and x<N and x%6==1
    assert N==6*prod(p for p,h,s,r in rows) and int(z["m"])==x**3
    for p,h,s,r in rows:
        assert x%p==r and pow(3,720,p)==1 and primitive_order(8,p)==h
        assert (pow(2,3*s+1,p)*pow(x,3,p)+1)%p==0
    assert all(primitive_order(2,p)==h and h%3 for p,h,a,r in rows[:6])
    assert all(primitive_order(2,p)==3*h for p,h,a,r in rows[6:])
    # Translate the first class, of modulus 4, to zero. Other phases are free.
    best=-1
    for a,b,c,d in product(range(10),range(8),range(5),range(20)):
        H=[s for s in range(40) if s%4!=0 and s%10!=a and s%8!=b and s%5!=c and s%20!=d]
        gains=[sum(s%4==t for s in H) for t in range(4)]
        # lcm(40,236)=2360. Each initially hit residue lifts 59 times.
        # The congruence s ≡ t (mod 236) adds one point for each compatible mod-40 hole.
        best=max(best,59*(40-len(H))+max(gains))
    assert best==1540
    base=Fraction(best,2360)
    masks=rows[:6]
    achieved=sum(any((s-a)%h==0 for p,h,a,r in masks) for s in range(2360))
    assert achieved==best and str(base)==z["base"]
    # Both remaining prime classes miss each of the first six and each other.
    for j in (6,7):
        p,h,a,r=rows[j]
        assert all((a-c)%gcd(h,k)!=0 for _,k,c,_ in rows[:j])
    extra=sum(Fraction(1,h) for p,h,s,r in rows[6:])
    assert str(base+extra)==z["high"]
    # A common shift in s maps the first six classes on k=3s+1 to those on k=3s+2.
    H=lcm(*(h for p,h,a,r in masks))
    shift=-pow(3,-1,H)%H
    assert all((3*shift+1)%h==0 for p,h,a,r in masks)
    # The final two prime orders are multiples of 3, so their chosen classes hit only k ≡ 1.
    covered=Fraction(1,3)+(2*base+extra)/3
    assert str(covered)==z["all"]
    total_cap=covered+Fraction(2,3)*Fraction(35,120001)
    assert str(total_cap)==z["upper"]
    print("Maximum covered column density for the eight small stationary primes and the cubic grid:",covered)
    print("Ceiling even with every stationary prime:",total_cap)
    return covered


if __name__=="__main__":
    main()
