"""Exact controls for product-ratio separation, reflected sum, and periodic defects."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd,lcm,prod
import json


@cache
def full_powers(x):
    primes=[]; remaining=x; p=2
    while p*p<=remaining:
        if remaining%p==0:
            q=1
            while remaining%p==0:
                q*=p; remaining//=p
            primes.append((p,q))
        p+=1
    if remaining>1:
        primes.append((remaining,remaining))
    return primes


def part(x,p):
    power=1
    while x%p==0:
        power*=p; x//=p
    return power


def product_controls():
    counts=Counter()
    for k in range(2,11):
        for n in range(61):
            early=list(range(n+1,n+k+1))
            left_lcm=lcm(*early); product=prod(early)
            for m in range(n+k,140):
                late=list(range(m+1,m+k+1))
                ratio=Fraction(prod(late),product)
                a,b=ratio.denominator,ratio.numerator
                delta=m-n
                assert m*(b-a)<(k+1)*b*delta
                counts['pairs']+=1
                for tag,D,sign,other in [('gap',delta,1,late),('sum',m+n+k+1,-1,late[::-1])]:
                    C=abs(b-sign**k*a)
                    assert C*left_lcm%D==0
                    factors=full_powers(D)
                    if len(factors)==1:
                        counts[tag+'_pure_power']+=1
                        assert m<((k-1)*(k+1)**2*b*b if sign==1 else 2*(k-1)*b*b)
                        if factors[0][0]==D:
                            assert m*(b-a)<(k+1)**2*b*b if sign==1 else m<2*b
                    for p,q in factors:
                        c=part(C,p)
                        u=1
                        while u*p<=k-1:
                            u*=p
                        i=max(range(k),key=lambda h:part(early[h],p))
                        g=gcd(q,early[i])
                        Z=b*early[i]-sign**(k-1)*a*other[i]
                        assert Z>0 and C%(q//g)==0
                        if g>u:
                            assert u*Z%(q*g)==0
                            counts[tag+'_unique']+=1
                        else:
                            assert q<=c*u
                            counts[tag+'_small']+=1
                        assert q*q<((k+1) if sign==1 else 1)*b*u*c*D
                        if c>1:
                            counts[tag+'_coefficient_prime']+=1
                        if u>1:
                            counts[tag+'_small_base']+=1
                        if q>p:
                            counts[tag+'_nonprime_power']+=1
    return dict(sorted(counts.items()))


def periodic_controls():
    rows=[]
    for k in range(1,8):
        period=lcm(*range(1,k+1))
        defects=[prod(range(n+1,n+k+1))//lcm(*range(n+1,n+k+1)) for n in range(period)]
        improved=0
        for d in range(period):
            cap=period//lcm(k,gcd(period,d))
            for n,earlier in enumerate(defects):
                later=defects[(n+d)%period]
                common=gcd(earlier,later)
                assert cap%((earlier//common)*(later//common))==0
                improved+=int(cap<period//k)
        rows.append({'k':k,'period':period,'all_residue_pairs':period**2,'smaller_divisor_budget':improved})
    return rows


def dimension_controls():
    rows=[]
    for t in range(1,13):
        h=t*(t-1)//2+1
        s=t*h+1
        assert h>=t and (t+1)*(h+1)-t*(t+1)//2==s+1
        assert s+1+s*(s-1)//2==s*(s+1)//2+1
        rows.append([t,h,s])
    return rows


if __name__=='__main__':
    print(json.dumps({'product':product_controls(),'periods':periodic_controls(),'contact_dimensions_t_h_s':dimension_controls()},indent=2))
