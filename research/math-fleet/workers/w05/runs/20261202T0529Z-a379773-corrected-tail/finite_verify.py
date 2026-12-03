"""Exact finite certificate for positive A379773 records above the threshold.
Run from any directory with Python 3.10 or newer. No external packages.
"""
from bisect import bisect_left
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json

BOUND = 293388480000


def primes_through(n):
    return [p for p in range(2,n+1) if all(p%q for q in range(2,isqrt(p)+1))]


PRIMES = primes_through(500)


def number(exponents):
    assert len(exponents) <= len(PRIMES)
    return prod(p**e for p,e in zip(PRIMES,exponents))


def score(exponents):
    return (prod(exponents) - prod(e-1 for e in exponents)
            - prod(e//2+1 for e in exponents) + prod(e//2 for e in exponents))


def certificates():
    candidates = json.loads(Path(__file__).with_name('finite-witnesses.json').read_text())
    rows = []
    for exponents in candidates:
        assert len(exponents) >= 2 and all(type(e) is int and e > 0 for e in exponents)
        assert max(exponents) >= 3
        rows.append((number(exponents),score(exponents)))
    rows.sort()
    assert all(a[1] < b[1] for a,b in zip(rows,rows[1:]))
    return [n for n,_ in rows],[s for _,s in rows]


def verify_rank(r, witnesses, scores):
    next_prime = PRIMES[r]
    caps = []
    for p in PRIMES[:r]:
        ell,t = 0,1
        while t <= next_prime*PRIMES[r+1]:
            ell += 1
            t *= p
        caps.append(2*ell+1)
    tally = dict(boxes=0, below=0, last_increment=0, comparison=0, other_increment=0)
    reverse = []

    @cache
    def bounds(i,least):
        # The r-th exponent is fixed outside the recursion. Indices 0 through i remain.
        upper = caps[:i+1]
        low = [max(least,3 if j==0 else 2) for j in range(i+1)]
        hi_n = number(upper)
        low_n = number(low)
        b_n,b_d = prod(e-1 for e in upper),prod(upper)
        c_n,c_d = 1,1
        for minimum,maximum in zip(low,upper):
            assert minimum <= maximum
            # Biggest possible factor (floor(e/2)+1)/e over this coordinate interval.
            n,d = 0,1
            for e in range(minimum,maximum+1):
                if (e//2+1)*d > n*e: n,d = e//2+1,e
            c_n,c_d = c_n*n,c_d*d
        g = gcd(b_n,b_d)
        h = gcd(c_n,c_d)
        return (hi_n,low_n,prod(upper),prod(e//2+1 for e in upper),
                b_n//g,b_d//g,c_n//h,c_d//h)

    # A,B,C,D are the four products on assigned exponents other than the final h.
    def visit(i,least,h,v,A,B,C,D):
        tally['boxes'] += 1
        hi_n,lo_n,hi_A,hi_C,bn,bd,cn,cd = bounds(i,least)
        if v*hi_n <= BOUND:
            tally['below'] += 1
            return
        # Sufficient for dominance after discarding p_(r+1) and increasing
        # the final exponent h: A_other ≥ h B_other + (h mod 2) C_other.
        if r>=2 and h*B*bn*cd+(h%2)*C*cn*bd <= A*bd*cd:
            tally['last_increment'] += 1
            return
        # F1=A-C increases weakly in every exponent >=2. Upper endpoints thus
        # bound target score. Lower endpoints bound the candidate's value.
        upper_score = h*A*hi_A-(h//2+1)*C*hi_C
        j = bisect_left(scores,upper_score)
        if j<len(scores) and witnesses[j] < v*lo_n:
            tally['comparison'] += 1
            return
        if i<0:
            exponents = tuple(reversed(reverse))+(h,)
            assert r>=2
            # Direct check using the unsimplified four-product expression.
            target = score((*exponents,1))
            assert any(score(tuple(e+(t==j) for t,e in enumerate(exponents))) >= target
                       for j in range(r)), (exponents,v,target)
            tally['other_increment'] += 1
            return
        for e in range(max(least,3 if i==0 else 2),caps[i]+1):
            reverse.append(e)
            visit(i-1,e,h,v*PRIMES[i]**e,A*e,B*(e-1),C*(e//2+1),D*(e//2))
            reverse.pop()

    for h in range(3 if r==1 else 2,caps[-1]+1):
        visit(r-2,h,h,next_prime*PRIMES[r-1]**h,1,1,1,1)
    return dict(r=r,**tally)


if __name__ == '__main__':
    w,s = certificates()
    print(json.dumps([verify_rank(r,w,s) for r in range(1,17)],indent=2))
