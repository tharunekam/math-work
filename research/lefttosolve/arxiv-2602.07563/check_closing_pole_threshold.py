"""Gaussian-rational physical and first-U threshold identities at closing surpluses."""
from functools import lru_cache
from math import prod
from sympy.polys.domains import QQ, QQ_I


def check(k, m, n, ratio):
    field = QQ_I
    one, zero = field(1), field(0)
    w0 = field(n * (m-k)) / (k*m)
    a = ratio*w0
    v = field(n)/k - a/k
    w = v - field(n)/m
    b = field(n-k)/k
    u = 1-a/n

    @lru_cache(None)
    def path(stage, live):
        horizon = m-stage
        following = path(stage+1, live+1) if stage<k else one
        death = live*path(stage, live-1) if live else zero
        price = field(m*n)*u/(k*(n-k+stage))
        return (horizon*following + death)/(horizon+live*(1-price))

    @lru_cache(None)
    def reverse(e, d):
        if not d:
            return one
        s = k-e
        lam = b*e+a*(one-field(e)/k)
        drop_unmarked = (one-field(d)/s)*reverse(e+1, d) if s>d else zero
        marked = field(d)/s*w/v*reverse(e+1, d-1)
        return (lam*(drop_unmarked+marked)+w*d*reverse(e, d-1))/(lam+d*(w+field(e)/m))

    no_death = prod((one-field(s)/m)/(one-field(n*s)*u/(k*(n-k+s))) for s in range(1,k+1))
    actual = path(1,1)/(no_death*(v/w)**k)
    assert actual == reverse(0,k)
    threshold_count = 0
    for first in range(1,k+1):
        survival, correction = one, zero
        for d in range(first,0,-1):
            unmarked = (one-field(d)/k)*reverse(1,d) if d<k else zero
            after = unmarked + field(d)/k*w/v*reverse(1,d-1)
            correction += survival*(a/(a+d*w))*after
            survival *= d*w/(a+d*w)
            assert reverse(0,first) == correction + survival*reverse(0,d-1)
            threshold_count += 1
    return threshold_count


if __name__ == '__main__':
    physical = thresholds = nonreal = 0
    ratios = [QQ_I(QQ(1,15)),QQ_I(QQ(-1,20)), QQ_I(QQ(1,16),QQ(1,9)), QQ_I(QQ(-1,12),QQ(1,11))]
    for k in range(2,9):
        for m in range(k+1,2*k+1):
            for n in {k, (k+m)//2, m}:
                for ratio in ratios:
                    thresholds += check(k,m,n,ratio)
                    physical += 1
                    nonreal += int(bool(ratio.y))
    print(f'{physical} exact physical normalizations, including {nonreal} nonreal marks')
    print(f'{thresholds} exact first-U threshold decompositions')
