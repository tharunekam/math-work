"""Rational finite tests for the denominator-cutoff product ledger."""
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
from verify_separated_prime_sieve import b3

def axis(row, q):
    size = len({a%q for a in row})
    thin = (Fraction(q, size)-1)**3/(q-1)**2
    longest = 0
    for u in range(1, q):
        if gcd(u,q) == 1:
            sites = sorted({a*u%q for a in row})
            longest = max(longest, max((y-x-1 for x,y in zip(sites,sites[1:]+[sites[0]+q]))))
    return max(thin, Fraction(longest,q)**6/3888)

def check(row, qs):
    n=len(row)
    ws=tuple(axis(row,q) for q in qs)
    terms=[]
    for j in range(len(qs)+1):
        for I in combinations(range(len(qs)),j):
            terms.append((prod(qs[k] for k in I),prod(ws[k] for k in I)))
    for Q in (1,5,15,32,80,150):
        actual=sum(w for d,w in terms if d<=Q)
        upper=Fraction(6*n**3-9*n**2+4*n,n**6)*(Q**2+Fraction(132,7)*(row[-1]-row[0]))
        assert actual<=upper

if __name__=='__main__':
    c=0
    for k in range(1,6):
        for t in combinations(range(1,17),k-1):
            row=(0,)+t
            if b3(row):
                check(row,(2,3,5,7,11,13));check(row,(4,9,5,7));c+=1
    print(f'{c} ordinary B3 rows and {12*c} exact truncated-product inequalities passed')
