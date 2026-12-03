"""Exact finite certificates used by the exclusion for all r>=17."""
import json
import math
from fractions import Fraction
from pathlib import Path

def prime(n):
    if n < 2: return False
    if n%2==0: return n==2
    return all(n%d for d in range(3,math.isqrt(n)+1,2))

def first_primes(start,count):
    result=[]
    while len(result)<count:
        if prime(start): result.append(start)
        start+=1
    return result

def caps(primes,r):
    pq=primes[r]*primes[r+1];caps=[]
    for p in primes[:r]:
        i=1
        while p**i<=pq:i+=1
        caps.append(2*i+1)
    return caps

def check():
    primes=first_primes(2,35);rows=[]
    for r in range(17,33):
        c=caps(primes,r)
        z=c[-1]*math.prod(Fraction(x-1,x) for x in c[:-1])+Fraction(3,4)**(r-1)
        assert z<1
        rows.append({'r':r,'caps':c,'numerator':z.numerator,'denominator':z.denominator})
    bins=[]
    breaks=[6,8,11,16,23,31]
    for lo,hi in zip(breaks,breaks[1:]):
        lower,upper=2**lo,2**hi
        witnesses=first_primes(upper,16)
        assert len(set(witnesses))==16 and all(p>upper and prime(p) for p in witnesses)
        assert witnesses[-1]**2 < lower**3
        bins.append({'lower_P':lower,'upper_P_exclusive':upper,
                     'witness_primes':witnesses})
    assert primes[18]==67
    uniform=7*Fraction(6,7)**14+Fraction(3,4)**14
    assert uniform<1
    return {'small_r':rows,'dyadic_bins':bins,'uniform_bound':{'numerator':uniform.numerator,'denominator':uniform.denominator},'largest_small_bound_decimal_for_orientation':float(max(Fraction(row['numerator'],row['denominator']) for row in rows))}
if __name__=='__main__':
    out=Path(__file__).with_name('tail-certificates.json')
    out.write_text(json.dumps(check(),indent=2)+'\n')
