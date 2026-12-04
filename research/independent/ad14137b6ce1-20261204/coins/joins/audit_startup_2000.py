"""Exact rational checks for the sharpened splice and room constants."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product


def charged_splice_checks(max_width):
    gaps = []
    for l in range(1, max_width + 1):
        U = 1 << l
        supports = defaultdict(set)
        for digits in product((-1, 0, 1), repeat=l):
            signed = sum(z << e for e, z in enumerate(digits))
            d = signed % U
            supports[d].add((digits.count(1) + int(signed < 0), digits.count(-1)))
        assert len(supports) == U
        worst = F(0)
        for costs in supports.values():
            params = {F(0), F(1)}
            for (p, n), (u, v) in combinations(costs, 2):
                slope = p - n - u + v
                if slope:
                    t = F(v - n, slope)
                    if 0 < t < 1:
                        params.add(t)
            dual = max(min(t*p + (1-t)*n for p, n in costs) for t in params)
            radius = min(max(p, n) for p, n in costs)
            assert radius <= dual + 1
            worst = max(worst, radius - dual)
        gaps.append(str(worst))
    return gaps


def room_checks():
    r = F(3567,1000)
    # Sparse-code dimension, Markov choice and floor losses.
    assert (1 + 12*F(1,6))/(1+r) < F(2,3)
    assert F(1,100)/(1+r) > F(1,460)
    assert F(25)/(1+r) < 6
    assert 8 * 2**7 == 1024
    # Fourier constant squared, replacing pi by 4.
    a = F(7,64)
    assert F(5,16)**2 / (2*a*(1-a)) < 1
    # The extra terms 2^(1-s/3), 2^(h-s), 2^(-s) together are at
    # most 4*2^(-s/3).  For s>=12000, sqrt(s)<=2^(s/4)
    # follows from 2^(s/2)>=s for integral s>=4.
    assert F(1,3) - F(1,4) > F(1,460)
    assert 109**2 < 12000 and F(20,19)**23 < 4
    sparse = F(1028,109) * 920 * 154 * F(19,20) / 2**26
    assert sparse < F(19,1000)
    # Dense branch dimension cap and its two alternatives.
    assert F(512,130)-F(3901,1000) > F(37,1000)
    assert 4*F(512,130)+1 < 17
    assert 3*(F(95,100)-F(919,1000)) > F(37,1000)
    # 100 successive heights per block. The normal geometric series is
    # sum (k+1)^2/8^k = (1+1/8)/(1-1/8)^3.
    series = (1+F(1,8))/(1-F(1,8))**3
    assert series == F(576,343)
    principal = F(100*6*2100*4*(6*2100+1),2**57)*series
    assert principal < F(1,1000000)
    # At s>=3h, all three residual terms together are <=4*2^(-.15h).
    # At each subsequent 100-height block the decay is another 2^-15.
    remainder = F(100*6*2100*4,2**300)/(1-F(1,2**15))**2
    assert principal + remainder < F(1,1000)
    assert F(98,100) + sparse + principal + remainder < 1
    return sparse, principal, remainder


if __name__ == "__main__":
    print("Maximum integral-radius excess at widths 1 through 8:", charged_splice_checks(8))
    print("Rational sparse, dense leading and dense remainder bounds:", *room_checks())
