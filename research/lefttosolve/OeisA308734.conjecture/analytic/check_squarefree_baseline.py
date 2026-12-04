"""Independent finite arithmetic checks for the squarefree-baseline lemma.
Not a search for Sun representations or a test of its lower-deviation conjecture.
"""
from collections import Counter, defaultdict
from itertools import product
from math import prod


def norm_counts(m):
    # Enumerate roots directly; no factor formulas enter this computation.
    a = [0] * m
    for x in range(m):
        for y in range(m):
            a[(x*x+y*y) % m] += 1
    return a


def primes_upto(n):
    return [p for p in range(2, n+1) if all(p % d for d in range(2, int(p**.5)+1))]


def order9(p):
    t, x = 1, 9 % p
    while x != 1:
        x = x*9 % p
        t += 1
    return t


def main():
    ps = primes_upto(97)
    count_checks = 0
    for p in ps[1:]:
        N = norm_counts(p)
        for r, observed in enumerate(N):
            expected = (p+1 if r else 1) if p % 4 == 3 else (p-1 if r else 2*p-1)
            assert observed == expected
            count_checks += 1
    assert [norm_counts(8)[r] for r in (1,2,5)] == [16,16,16]
    W, odd = 840, (3,5,7)
    direct = norm_counts(W)
    local = {p:norm_counts(p) for p in (8,*odd)}
    for r, observed in enumerate(direct):
        assert observed == prod(local[p][r%p] for p in (8,*odd))
    B,D = 4,3
    K = B*D
    baseN = 16*prod(p-1 if p%4==1 else p+1 for p in odd)
    shapes = list(product((1,4,16), repeat=2))
    phase_checks = 0
    for n in range(W):
        if n%4 == 0:
            continue
        for u,v in shapes:
            if (n-u-v)%8 not in (1,2,5):
                continue
            residuals = [n-u*9**b-v*25**d for b in range(1,B+1) for d in range(1,D+1)]
            hits = Counter(p for r in residuals for p in odd if p%4==3 and r%p==0)
            vals = [direct[r%W] for r in residuals]
            for r,z in zip(residuals,vals):
                penalty = prod(p+1 for p in odd if p%4==3 and r%p==0)
                assert z*penalty >= baseN
            assert sum(vals)**K * prod((p+1)**j for p,j in hits.items()) >= (K*baseN)**K
            phase_checks += 1
    # Direct residue multiplicities on a short physical grid, including periods
    # longer than the exponent interval.  Check the fiber bound independently.
    fiber_checks = long_periods = 0
    for p in ps:
        if p<=3 or p%4!=3:
            continue
        h = order9(p)
        if h>B:
            long_periods += 1
        assert pow(9,h,p)==1 and all(pow(9,j,p)!=1 for j in range(1,h))
        for u,v in shapes:
            counts = Counter((u*9**b+v*25**d)%p for b in range(1,B+1) for d in range(1,D+1))
            for n in range(p):
                assert counts[n] <= D*((B+h-1)//h)
                fiber_checks += 1
    # The grouped order-product inequality underlying the uniform loss bound.
    groups = defaultdict(list)
    for p in primes_upto(1000):
        if p>3 and p%4==3:
            groups[order9(p)].append(p)
    for t,group in groups.items():
        assert (9**t-1)%prod(group)==0
    print('direct odd-prime norm counts:', count_checks)
    print('dyadic admissible norm counts: 3')
    print('direct CRT counts at W=840:', len(direct))
    print('physical-grid exact geometric-penalty inequalities:', phase_checks)
    print('fiber hit bounds:', fiber_checks)
    print('inert primes with order9 > B in fiber check:', long_periods)
    print('exact grouped-order divisibility checks:', len(groups))
    print('PASS (local arithmetic only; no global pointwise positivity claim)')


if __name__ == '__main__':
    main()
