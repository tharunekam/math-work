"""Check the commutator and support estimates using finite permutations and fractions."""
from fractions import Fraction
from itertools import permutations
from math import gcd, isqrt
from random import Random


def moved(p):
    return {i for i, value in enumerate(p) if i != value}


def moved_commutator(p, q):
    # The permutations pq and qp differ at as many points as [p,q] moves.
    return sum(p[q[i]] != q[p[i]] for i in range(len(p)))


def divisors(n):
    return {value for d in range(1, isqrt(n)+1) if n%d == 0 for value in (d,n//d)}


def main():
    checks = one = bounds = 0
    for s in range(2, 7):
        group = list(permutations(range(s)))
        for p in group:
            a = moved(p)
            for q in group:
                b = moved(q); inter = a & b
                comm = moved_commutator(p,q)
                assert comm <= 3*len(inter)
                if len(inter) == 1:
                    assert comm == 3
                    one += 1
                if any(p[x] not in b for x in inter):
                    assert comm != 0
                checks += 1
    for h in range(4,300):
        for t in range(4,h+1):
            s = 4*h+7
            assert 3*Fraction(s+t*t-4*t+2,s-t) < t
            bounds += 1
    samples=[]
    for h in range(6,140,2):
        if h % 3 != 0 or (h & -h).bit_length()%2:
            continue
        for a in range(33,15000,2):
            b=a+2*h;K=a*((b-1)//2)
            if gcd(a,b)!=1 or gcd(a*b,3)!=1 or gcd(K,h)!=1:
                continue
            ds=[v for v in divisors(K) if v>h]
            if all(v>=5 and v>min(1+(h-1)**2,4*h+6) for v in ds):
                samples.append((a,b,h,K,min(ds)))
                break
    assert (47,59,6,1363,29) in samples
    print(f'{checks} ordered permutation pairs; {one} single-overlap commutators; {bounds} conditional-mean inequalities')
    print('First eligible examples with selected gaps (a,b,h,K,smallest divisor exceeding h):', samples)
if __name__ == '__main__':
    main()
