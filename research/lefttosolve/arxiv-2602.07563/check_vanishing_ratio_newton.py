"""Verify the Newton recursion and every coefficient of its truncation defect."""
from functools import lru_cache
from math import comb, prod
from sympy.polys.domains import QQ, QQ_I


def falling(s, j):
    return prod(range(s - j + 1, s + 1))


def check(k, g, h, a):
    zero, one = QQ_I.zero, QQ_I.one
    n, m = k + h, k + g
    w0 = one * n * g / (k * m)
    K = m * w0
    w = w0 / (one + a/k)
    v = one * n/k - a*w/k
    p = w/v
    beta = one*h/(k*w0)
    kappa = (one + a/k)/K

    def rate(e):
        return beta*e + a*(one - (one - beta)*e/k)

    def transitions(fun, e, d):
        s = k-e
        unmarked = (one - one*d/s)*fun(e+1, d) if d < s else zero
        marked = one*d/s*p*fun(e+1, d-1) if d else zero
        return rate(e)*(unmarked+marked) + (d*fun(e, d-1) if d else zero)

    @lru_cache(None)
    def value(e, d):
        if d == 0:
            return one
        return transitions(value, e, d)/(rate(e)+d*(one+kappa*e))

    @lru_cache(None)
    def coefficient(e, j):
        s = k-e
        if j > s:
            return zero
        difference = sum((-1)**(j-i)*comb(j,i)*value(e,i) for i in range(j+1))
        return falling(s,j)*difference

    def source(e, j):
        s = k-e
        return j*(rate(e)*(p-one)*coefficient(e+1,j-1) -
                  kappa*e*(s-j+1)*coefficient(e,j-1))

    identities = defects = 0
    for e in range(k):
        s = k-e
        for j in range(1, s+1):
            lhs = (rate(e) + j*(one+kappa*e))*coefficient(e,j)
            assert lhs == rate(e)*coefficient(e+1,j) + source(e,j)
            identities += 1
    for cutoff in range(1,min(4,k)+1):
        @lru_cache(None)
        def polynomial(e, d):
            return sum(one*comb(d,j)*coefficient(e,j)/falling(k-e,j)
                       for j in range(min(d,cutoff)+1))

        for e in range(k):
            s, r = k-e, cutoff+1
            for d in range(s+1):
                defect = (transitions(polynomial,e,d) -
                          (rate(e)+d*(one+kappa*e))*polynomial(e,d))
                predicted = one*comb(d,r)*source(e,r)/falling(s,r) if r <= d else zero
                assert defect == predicted
                defects += 1
    return identities, defects


if __name__ == '__main__':
    totals = [0,0]
    parameters = [QQ_I(QQ(2,7)), QQ_I(QQ(-3,7),QQ(7,2)),
                  QQ_I(QQ(1,6),QQ(-4,3))]
    designs = 0
    for k in range(2,8):
        for g in range(1,5):
            for h in sorted({0,1,g//2,g}):
                for a in parameters:
                    counts = check(k,g,h,a)
                    totals = [x+y for x,y in zip(totals, counts)]
                    designs += 1
    print(f'{designs} exact Gaussian-rational board/mark combinations')
    print(f'{totals[0]} Newton coefficient recurrences')
    print(f'{totals[1]} finite-polynomial generator defects')
