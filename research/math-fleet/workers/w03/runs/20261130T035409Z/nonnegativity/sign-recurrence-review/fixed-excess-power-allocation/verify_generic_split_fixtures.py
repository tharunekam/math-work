#!/usr/bin/env python3
"""Two declared partition profiles at p=13,q=19; no coefficient scan.

One profile exhibits the exact failure of an unrestricted split.  The
other checks a source with exactly one one and recovery from non-p parts,
including a non-p part larger than p.  The uniform theorem is symbolic.
"""
from collections import Counter
from fractions import Fraction
from math import gcd, factorial, prod, isqrt
import json


def primes(n):
    return [p for p in range(2,n+1)
            if all(p % d for d in range(2,isqrt(p)+1))]


def valuation(n,p):
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v


def cp(p,a,k):
    # Literal prime-power divisor definition of the Ramanujan sum.
    return sum(p**j * (1 if a-j==0 else -1 if a-j==1 else 0)
               for j in range(min(a,valuation(k,p))+1))


def moment(parts,degree,squarefree=False):
    result=Fraction(1)
    for p in primes(degree):
        height=1 if squarefree else valuation(degree,p)+1
        local=sum((Fraction(prod(cp(p,a,k) for k in parts),p**a)
                   for a in range(height+1)),start=Fraction(0))
        result*=local/Fraction(p+1,p)
    return result


def z(parts):
    return prod(k**v*factorial(v) for k,v in Counter(parts).items())


def split(mu,p,b,a):
    rest=list(mu)
    rest.remove(1)
    source=tuple(sorted([p*p]+[p*k for k in rest]))
    multiplicity=rest.count(b)
    rest.remove(b)
    donor=tuple(sorted([p*a,p*(p-a),b*a,b*(p-a)]+[p*k for k in rest]))
    return source,donor,multiplicity


def recover(donor,p):
    nonmultiples=[k for k in donor if k%p]
    assert len(nonmultiples)==2
    b=gcd(*nonmultiples)
    a=min(nonmultiples)//b
    assert sorted(nonmultiples)==[b*a,b*(p-a)]
    rest=list(donor)
    for k in [b*a,b*(p-a),p*a,p*(p-a)]:
        rest.remove(k)
    assert all(k%p==0 for k in rest)
    return tuple(sorted([1,b]+[k//p for k in rest])),b,a


def main():
    p,q=13,19
    assert p in primes(p) and q in primes(q) and p<q<2*p
    n=p*q
    S=p+(p-1)**4
    results=[]

    # Failure: prime3 occurs once in mu, but the unrestricted a=6 adds
    # two occurrences and changes its positive factor to -5/4.
    mu=(1,1,2,3)
    source,donor,m=split(mu,p,1,6)
    m_mu=moment(mu,sum(mu))
    m_donor=moment(donor,n)
    assert m_mu==Fraction(1,12)
    assert m_donor==-Fraction(4461035,1344)
    assert moment(donor,n,True)==m_donor and gcd(*donor)==1
    assert recover(donor,p)==(mu,1,6)
    assert sum(donor)==n and len(donor)==6
    results.append({'case':'unrestricted_split_sign_failure','p':p,'q':q,
      'degree':n,'mu':list(mu),'mu_moment':str(m_mu),'b':1,'a':6,
      'source':list(source),'donor':list(donor),'donor_actual_moment':str(m_donor),
      'single_incidence_prime':3,'incidence_change':[1,3],
      'whole_coefficient_evaluated':False})

    # Exactly one one: b=2 appears three times. The two non-p parts are
    # 10 and16, so recovery must use divisibility, not the inequality k<p.
    mu=(1,2,2,2)
    source,donor,m=split(mu,p,2,5)
    m_mu=moment(mu,sum(mu))
    m_source_sf=moment(source,n,True)
    m_donor=moment(donor,n)
    assert m_mu==Fraction(1,3) and m==3
    assert m_source_sf==m_mu*Fraction(S,p+1)
    assert m_donor==Fraction(145243,84)>0
    assert moment(donor,n,True)==m_donor and gcd(*donor)==1
    assert recover(donor,p)==(mu,2,5)
    assert Fraction(z(source),z(donor))==Fraction(p*m,2*5**2*8**2)
    ratio=(m_donor/z(donor))/(m_source_sf/z(source))
    assert ratio==Fraction(273,6400)
    # D=3 gives M=4,B=3; a=5 satisfies the proof's residue 2p mod3.
    assert 5%3==(2*p)%3 and 5>4 and p-5>4
    results.append({'case':'one_one_source_and_exact_recovery','p':p,'q':q,
      'degree':n,'mu':list(mu),'mu_moment':str(m_mu),'b':2,'a':5,
      'b_multiplicity_after_removing_one':m,'source':list(source),
      'donor':list(donor),'non_p_parts':[10,16],
      'donor_actual_moment':str(m_donor),'ratio_to_squarefree_source':str(ratio),
      'denominator_ratio':str(Fraction(z(source),z(donor))),
      'whole_coefficient_evaluated':False})

    print(json.dumps({'status':'PASS','fixtures':results,
      'scope':'Two fixed partition profiles, with every prime/power at their required cutoff',
      'coefficient_scan':False,'gigantic_symbolic_threshold_materialized':False,
      'uniform_theorem_proved_by_fixtures':False,'lean_claim':False},indent=2))


if __name__=='__main__':
    main()
