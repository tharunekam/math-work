"""Exact arithmetic checks at each cutoff; monotonicity is justified in the report."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from hashlib import sha256


def audit_cutoffs():
    n = 25_000_000
    q0_min, q0_max = Q(16,121), Q(9,64)
    shift = Q(14,n)
    assert min(q0_min-Q('.12'), Q('.46')-3*q0_max,
               5*q0_min-Q('.55'), 4*q0_min-Q('.52'))-shift > Q(1,200)
    for j in (1,2,3):
        # Conditional binomial vs Poisson normalization error is <= 5j/n.
        gap = j*j*q0_min-Q(j*j,8) - Q(5*j,n) - Q(j,2*n) - Q(1,2*n*n)
        assert gap > Q(1,200)
    assert 256*q0_min/40320 > Q(1,1300)
    assert Q(1,2)*Q(18,49)**2 > Q(1,20)
    assert Q(191,4802)*100-Q(1,2)-Q(1,2)**99 > 2
    assert Q(8,3)**9 > 4500 and Q(8,3)**18 > n
    assert Q(n,160000) > 64+9+3*18
    assert Q(1,160000) > Q(3,n)
    assert Q(8,3)**4 > 20

    n = 42_000
    q0_min, q0_max = 1/Q('7.39'), 1/Q('7.38')
    assert min(q0_min-Q('.02'), Q('.46')-3*q0_max,
               5*q0_min-Q('.55'), 4*q0_min-Q('.502'))-Q(14,n) > Q('.038')
    assert 2*Q(11,4)/Q(n,1000) < Q(16,121)
    assert Q('.002')*n*n-2*n > Q(n*n,1000)
    assert Q(n*n,1000)/(Q('.92')*n-2)+1 < Q('.02')*n
    assert Q('.04')*n-Q(1,2)>Q('.035')*n
    assert Q('.038')**2 < Q('.002') and Q('.038')**2 < 2*Q('.035')**2
    # (2n-1)/(2n^2-18n+1) <= 1.01/n follows by replacing the top with 2n.
    assert 2/(2-Q(18,n)) < Q('1.01')
    assert Q('1.01')/(1-Q('1.01')/n) < Q('1.02')
    assert 16*Q('1.02') < 17
    assert Q(8,3)**11 > n
    assert Q('.038')**2*n > 17+9+3*11
    assert Q('.038')**2 > Q(3,n)

    for D in range(1,26):
        for d in range(D+1):
            for j in range(d+1):
                for b in range(j+1):
                    assert comb(d-b,j-b)*comb(D-b,D-d) == comb(D-b,j-b)*comb(D-j,d-j)


if __name__ == '__main__':
    audit_cutoffs()
    research = Path(__file__).resolve().parents[1]
    for f in ['contraction/large-n-anchor.md','contraction/common-shift-donor.md',
              'combinatorial/scalar-base-proof.md','occupancy-bound/strong-donor-event.md']:
        print(sha256((research/f).read_bytes()).hexdigest(), f)
    print('All rational checks passed.')
