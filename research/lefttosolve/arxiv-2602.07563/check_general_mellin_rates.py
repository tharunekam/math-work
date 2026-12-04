"""Exact variable-V-rate normalization checks for the nonsaturated saddle.

Only identities are tested; asymptotic nonvanishing uses the analytic proof.
"""
from collections import Counter
from sympy import QQ, QQ_I
from check_balanced_mellin_rates import physical_transform

ONE = QQ_I.one
ZERO = QQ_I.zero


def normalized_reverse(m, n, k, a):
    beta = QQ(n-k, n)
    tau = QQ(k, m)
    delta = a/k
    u = 1-delta
    h = beta-delta
    t = a/h
    gap = 1-beta-tau
    g0 = gap/beta
    chi = 1+g0*(1+t/k)
    alpha0 = tau*(1-beta)/beta
    alpha = alpha0*(1+t/k)
    q = (u-tau)/u
    assert h == beta*k/(k+t)
    assert chi == (u-tau)/h
    assert alpha == tau*(1-beta)/h
    assert u == (k+(1-beta)*t)/(k+t)
    row = {0: ONE}
    for s in range(1, k+1):
        e = k-s
        lam = t+e
        assert lam == (a+h*e)/h
        current = {0: ONE}
        for d in range(1, s+1):
            value = lam*(1-QQ(d, s))*row[min(d, s-1)]
            value += lam*QQ(d, s)*q*row[d-1]
            value += chi*d*current[d-1]
            current[d] = value/(lam+chi*d+alpha*QQ(e*d, k))
        row = current
    return row[k], 1/q


def main():
    counts = Counter()
    args = [ZERO, QQ_I(QQ(1, 3), QQ(1, 5)), QQ_I(0, QQ(1, 2)),
            QQ_I(QQ(1, 2), 0), QQ_I(QQ(5, 4), QQ(3, 7)),
            QQ_I(QQ(-1, 5), QQ(1, 7))]
    for k in (2, 4, 6):
        for n in (k+1, 2*k, 4*k):
            for m in (n+1, 2*n, 8*n):
                for a in args:
                    value, z0 = normalized_reverse(m, n, k, a)
                    counts['exact_variable_rate_normalizations'] += 1
                    if a == ZERO:
                        assert value == ONE
                        counts['first_pole_values'] += 1
                    else:
                        actual, h0 = physical_transform(m, n, k, 1-a/k)
                        assert actual == h0*z0**k*value
                        counts['independent_physical_comparisons'] += 1
    print(dict(sorted(counts.items())))


if __name__ == '__main__':
    main()
