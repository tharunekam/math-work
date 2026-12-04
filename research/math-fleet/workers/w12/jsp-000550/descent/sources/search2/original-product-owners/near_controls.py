"""Exact k=5, coefficient 6 controls for finite local congruences and real approximation."""
from fractions import Fraction
from math import lcm, prod
import json

def radical_interval(num, exponent, digits):
    scale=10**digits
    lo,hi=0,2*scale
    radicand=num*scale**exponent
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**exponent<=radicand:
            lo=mid
        else:
            hi=mid
    return Fraction(lo,scale),Fraction(hi,scale)

def convergents(count):
    lower,upper=radical_interval(6,5,180)
    p0,p1=0,1; q0,q1=1,0
    for _ in range(count):
        v=lower.numerator//lower.denominator
        assert v==upper.numerator//upper.denominator
        p0,p1=p1,p0+v*p1
        q0,q1=q1,q0+v*q1
        yield p1,q1
        lower,upper=1/(upper-v),1/(lower-v)

def main():
    modulus=12600
    records=[]; above=below=0; checked=0
    cf=list(convergents(42))
    for (old_p,old_q),(p,q) in zip(cf,cf[1:]):
        determinant=q*old_p-old_q*p
        assert abs(determinant)==1
        # x=3, y=4 is the overlapping k=5 control in integer center coordinates.
        r=modulus+((3*old_p-4*old_q)*determinant)%modulus
        s=3*modulus+((4*q-3*p)*determinant)%modulus
        x,y=r*q+s*old_q,r*p+s*old_p
        assert (x-3)%modulus==0 and (y-4)%modulus==0 and y-x>=5
        delta_numerator=6*x**10-(x*y)**5
        sign=1 if delta_numerator>0 else -1
        assert (6*old_q**5-old_p**5)*sign>0
        offset=36*modulus**2
        assert (x*y+offset)**5>6*x**10
        assert x*y-offset<0 or (x*y-offset)**5<6*x**10
        # The dominant penultimate error makes the lower bound strict.
        assert (2*x*y+sign*modulus**2)**5*sign < (6*(2*x*x)**5)*sign
        early=list(range(x-2,x+3)); late=list(range(y-2,y+3))
        le=lcm(*early); ll=lcm(*late)
        assert prod(early)//le==2 and prod(late)//ll==12 and le!=ll
        assert (prod(late)-6*prod(early))%modulus==0
        assert (ll-le)*sign<0
        for prime in (2,3,5,7):
            base=60
            a_val,b_val=le,ll
            while base%prime==0:
                assert a_val%prime==b_val%prime==0
                base//=prime; a_val//=prime; b_val//=prime
            assert a_val%prime and b_val%prime
        if ll>le: above+=1
        else: below+=1
        checked+=1
        if len(records)<4:
            records.append({'earlier_start':x-3,'later_start':y-3,'lcm_greater':'early' if le>ll else 'late'})
    print(json.dumps({'k':5,'product_ratio':[6,1],'modulus':modulus,'pairs_checked':checked,'matching_local_primes':[2,3,5,7],
                      'late_lcm_greater':above,'early_lcm_greater':below,'first_pairs':records},indent=2))

if __name__=='__main__':
    main()
