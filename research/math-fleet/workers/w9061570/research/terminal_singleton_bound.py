"""Certify minimum numbers of singleton primes when a decimal fixed point ends in zeroes."""
import json
from math import isqrt
from fractions import Fraction
from pathlib import Path

def primes(limit):
    s=bytearray(b'\x01')*(limit+1);s[:2]=b'\x00\x00'
    for j in range(2,isqrt(limit)+1):
        if s[j]:s[j*j::j]=bytes((limit-j*j)//j+1)
    return [i for i,ok in enumerate(s)if ok]

def main():
    ps=primes(25000)
    gain=Fraction(json.loads(Path('powerful-width-bound.json').read_text())['full_budget'])
    result={}
    for copies in (2,3):
        last_min=10**copies
        for s,q in enumerate(ps[1:]):
            # q is the (s+2)nd prime, so no fixed point with s singleton
            # factors can have a smaller largest prime: 2 and 5 are repeated.
            upper=gain.numerator*100**s*last_min
            lower=gain.denominator*q**(last_min-2)
            if upper>lower:
                result[str(copies)]=dict(singleton_primes_lower_bound=s,
                    first_unexcluded_prime_bound=q,smaller_counts_individually_excluded=s)
                break
        else:raise ValueError('increase sieve bound')
    Path('terminal-singleton-bound.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result)
if __name__=='__main__':main()
