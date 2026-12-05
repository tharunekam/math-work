"""Replay the exact finite caps in the free squarefree odd-support classification."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod


def factor(n):
    z = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            z[p] = z.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        z[n] = 1
    return z


def blocked(parent, bound, absent, unavailable):
    """Every smaller positive even multiplier fails an indicated local requirement."""
    for k in range(2, bound, 2):
        q = k*parent - 1
        if k % 3 != 2 or gcd(k, prod(unavailable)) != 1 or q in absent:
            continue
        assert any(q % d == 0 for d in range(2, isqrt(q)+1)), (parent, k, q)


def cap(prefix, multiplier):
    c = prefix[-1]
    return 1 - 1/(prod(F(p+1, p) for p in prefix)*F(multiplier*c, multiplier*c-2))


def join(x, y, X):
    return x + (1 - x/X)*y


def mobius_squarefree_factor(base, primes):
    product = F(1)
    for k in range(len(primes)+1):
        for sub in combinations(primes, k):
            value = 1 + base**prod(sub)
            product *= F(value)**((-1)**(len(primes)-k))
    assert product.denominator == 1
    return product.numerator


def free_component(factors, C):
    seeds = factor(C)
    if any(e != 1 or factors.get(p) != 1 for p,e in seeds.items()):
        return None
    todo, part = set(seeds), set()
    while todo:
        p = todo.pop()
        if p in part:
            raise ValueError("reused ordinary supplier")
        part.add(p)
        odd = {q:e for q,e in factor(p+1).items() if q != 2}
        if any(e != 1 or factors.get(q) != 1 for q,e in odd.items()):
            return None
        if set(odd) & (part | todo):
            raise ValueError("an ordinary child is supplied twice")
        todo.update(odd)
    return part


def examples():
    free, classifications = [], 0
    for n in (6, 60, 90, 87360, 146361946186458562560000):
        factors = factor(n)
        assert prod(1+p**e for p,e in factors.items()) == 2*n
        a = factors[2]
        L = a & -a
        m = a // L
        t = L.bit_length()-1
        odd = factor(m)
        k = len(odd)
        charge = sum(e for p,e in factors.items() if p != 2 and e > 1)
        if k:
            E = (prod(e+1 for e in odd.values())+prod(1-e for e in odd.values()))//2
            eta = int(t == 1 and m % 3 == 0 and factors.get(7) == factors.get(13) == 1)
            assert charge >= (E + (1 << (k-1))-1-eta if t else prod(e+1 for e in odd.values())-1)
        for r in range(1,k+1,2):
            for sub in combinations(odd, r):
                d = prod(sub)
                C = mobius_squarefree_factor(1 << L, sub)
                part = free_component(factors, C)
                expected = t == 1 and d == 3 and factors.get(7) == factors.get(13) == 1
                assert (part is not None) == expected
                if expected:
                    assert part == {7,13}
                    free.append((n,d))
                classifications += 1
    return classifications, free


def main():
    excluded = (3,5,7,11,13)
    blocked(31,8,{61},excluded)
    blocked(61,16,{487},excluded)
    blocked(487,8,set(),excluded)
    blocked(127,16,set(),excluded)
    blocked(7,32,{13},excluded)
    blocked(13,32,{103},excluded)
    blocked(103,8,set(),(3,5,7))

    main31 = max(cap([31],8), cap([31,61],16), cap([31,61,487],8))
    later127 = cap([127],16)
    assert main31 == F(101,2048) and later127 == F(9,1024)
    assert factor((1<<11)-1) == {23:1,89:1}
    large = F(1,1<<12)/(1-F(1,4))
    assert large == F(1,3072)
    bound = main31+later127+large
    assert 16*bound == F(359,384) < F(239,255)

    low = 4*(1-F(4,5)/(1-F(1,960)))
    no13 = 4*cap([7],32)
    no103 = 4*cap([7,13],32)
    after103 = 4*cap([7,13,103],8)
    assert no13 == F(17,32) and 4*bound == F(359,1536)
    assert join(no13,4*bound,4) < F(44,59)
    assert no103 == F(49,64) and 4*(later127+large) == F(7,192)
    assert join(no103,4*(later127+large),4) < low
    assert F(128,103)*F(128,127) > F(5,4)
    assert after103 == F(101,128) and after103+4*large < low
    assert F(23,24) < 1-F(32,32**2-1)
    assert pow(2,6,11) == 9 and (4*9-3)%11 == 0
    for t in range(4,101,4):
        assert pow(2,t,10) == 6
    checked, free = examples()
    print("X=16:",16*bound,"<",F(239,255))
    print("X=4, with and without 13/103:",
          join(no13,4*bound,4),"<",F(44,59),";",
          join(no103,4*(later127+large),4),"<",low,";",after103+4*large,"<",low)
    print("Five known integers; occupied odd squarefree indices:",checked,"free:",free)


if __name__ == "__main__":
    main()
