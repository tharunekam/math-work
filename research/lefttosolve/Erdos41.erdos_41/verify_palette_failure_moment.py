"""Replay the rational site-by-site upper moment without real approximations."""
from fractions import Fraction
from itertools import combinations
from math import prod
from verify_separated_prime_sieve import b3

def ceiling_cube(v):
    lo=0
    hi=1
    while hi**3 < v: hi*=2
    while lo+1<hi:
        m=(lo+hi)//2
        if m**3<v: lo=m
        else: hi=m
    return hi

def check(row, qs, key):
    n=len(row); R=row[-1]-row[0]; M=prod(qs)
    U=ceiling_cube(8*R+6*M+4*n*n*M)
    scores=[1]*n;bound=Fraction(U)
    for j,q in enumerate(qs):
        shift=(key+2*j)%q
        residues={(a**3+shift)%q for a in range(q)}
        s=len(residues);h=q*((s-1)**2+q-1);l=s*s*(q-1)
        assert h==l+(q-s)**2
        base=(key+j)%3+1;tilt=(key+3*j)%5+1
        bound*=base+tilt*Fraction(2*h+l,3*h)
        for i,a in enumerate(row):scores[i]*=base+tilt*int(a%q in residues)
    assert sum(scores)<=bound

if __name__=='__main__':
    count=0
    for n in range(1,6):
        for tail in combinations(range(1,17),n-1):
            row=(0,)+tail
            if not b3(row):continue
            for key in range(4):
                check(row,(7,13,19),key);check(row,(4,7,9,13),key);count+=2
    print(count,'exact rational physical site moments passed')
