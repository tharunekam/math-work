"""Exact checks of the true balanced-price Mellin normalization and loss mean.

This finite replay checks identities, not the asymptotic analytic theorem.
"""
from collections import Counter
from sympy import QQ, QQ_I, symbols, integrate, log, simplify

ONE = QQ_I.one
ZERO = QQ_I.zero


def physical_transform(m, n, k, u):
    future = {d: ONE for d in range(k + 1)}
    h0 = ONE
    for s in range(k, 0, -1):
        current = {s: future[s]}
        for d in range(s - 1, -1, -1):
            price = QQ(m*n*(s-d), k*(n-k+s)*(m-d))
            current[d] = ((m-s)*future[d] + (s-d)*current[d+1]) / ((m-d)*(1-price*u))
        h0 *= (1-QQ(s, m))/(1-QQ(n*s, k*(n-k+s))*u)
        future = current
    return future[0], h0


def reverse_mellin(n, k, a):
    tau = QQ(k, n)
    beta = 1-tau
    delta = a/k
    u = 1-delta
    t = a/(beta-delta)
    q = beta*k/(k+tau*t)
    alpha = tau*tau*(k+t)/(beta*k)
    assert q == (beta-delta)/u
    assert alpha == tau*tau/(beta-delta)
    assert t*beta/(k+t) == delta
    row = {0: ONE}
    for s in range(1, k+1):
        e = k-s
        lam = t+e
        assert (a+(beta-delta)*e)/(beta-delta) == lam
        current = {0: ONE}
        for d in range(1, s+1):
            # Uniform U deletion, a marked U deletion, and a V deletion.
            numerator = lam*(1-QQ(d, s))*row[min(d, s-1)]
            numerator += lam*QQ(d, s)*q*row[d-1] + d*current[d-1]
            current[d] = numerator/(lam+d+alpha*QQ(e*d, k))
        row = current
    return row[k], 1/q


def main():
    counts = Counter()
    args = [ZERO, QQ_I(QQ(1, 3), QQ(1, 5)), QQ_I(0, QQ(1, 2)),
            QQ_I(QQ(1, 2), 0), QQ_I(QQ(5, 4), QQ(3, 7)),
            QQ_I(QQ(-1, 5), QQ(1, 7))]
    for k in range(2, 7):
        for n in (k+1, 2*k, 3*k):
            for a in args:
                actual, z0 = reverse_mellin(n, k, a)
                counts['exact_normalizations'] += 1
                if a == ZERO:
                    assert actual == ONE
                    counts['first_pole_values'] += 1
                else:
                    f, h0 = physical_transform(n, n, k, 1-a/k)
                    assert f == h0*z0**k*actual
                    counts['independent_physical_comparisons'] += 1
    x, v = symbols('x v', positive=True)
    p = x*(1/v-1)/(1-x)
    i1 = x*(-log(x)-1+x)/(1-x)
    i2 = x*x*(1/x-x+2*log(x))/(1-x)**2
    assert simplify(integrate(p, (v, x, 1))-i1) == 0
    assert simplify(integrate(p*p, (v, x, 1))-i2) == 0
    counts['symbolic_loss_integrals'] = 2
    # E[e(k-e)] for e ~ Binomial(k-1,p), including the fixed endpoint.
    k, p = symbols('k p')
    mean = (k-1)*p
    variance = (k-1)*p*(1-p)
    assert simplify(k*mean-variance-mean**2 - ((k-1)**2*p-(k-1)*(k-2)*p**2)) == 0
    counts['distinguished_endpoint_corrections'] = 1
    print(dict(sorted(counts.items())))


if __name__ == '__main__':
    main()
