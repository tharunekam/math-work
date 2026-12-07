"""Exact Gaussian-rational checks for REVERSE_COUNT_FIRST_POLE_CAP.md.

Run with Python 3 and SymPy (QQ and QQ_I exact arithmetic domains).
"""
from collections import Counter
from math import comb

from sympy import QQ, QQ_I


def check_board(m, n, k, direction, counts):
    unit = QQ_I.one
    theta = QQ(n, m)
    eta = 1 - theta
    delta = (eta**2 / (20*n)) * direction
    u = unit - delta
    b = n - k
    v = QQ(n, k)*u
    w = v - theta
    z = v/w
    q = {(0, 0): unit}
    reverse = {(0, 0): unit}
    references = {}
    for s in range(1, k + 1):
        x = 1 - QQ(n*s, k*(b+s))*u
        references[s] = x
        lam = (b+s)*x
        e = k - s
        q[s, 0] = unit
        reverse[s, 0] = unit
        for d in range(1, s + 1):
            frac = QQ(d, s)
            pivot = lam + d*(w + QQ(e, m))
            assert pivot.x > 0
            physical_scale = QQ(m*n*(s-d), k*(b+s)*(m-d))
            assert pivot == (b+s)*(1-QQ(d, m))*(1-physical_scale*u)
            q[s, d] = (lam*(1-frac)*q.get((s-1, d), 0)
                       + QQ((b+s)*d, m)*q[s, d-1]) / pivot
            reverse[s, d] = (lam*((1-frac)*reverse.get((s-1, d), 0)
                                   + frac*reverse[s-1, d-1])
                             + v*d*reverse[s, d-1]) / pivot
            assert reverse[s, d] == sum(comb(d, j)*q[s, j] for j in range(d+1))
            residual = lam*(1-frac) + lam*frac*w/v + w*d - pivot
            assert residual == -QQ(e*d, m) - lam*frac*theta/v
            counts["triangle_states"] += 1

    err = reverse[k, k]/z**k - 1
    assert err.x**2 + err.y**2 <= QQ(2*k, 9*m)**2
    counts["margins"] += 1
    if u == unit:
        assert reverse[k, k] == unit*QQ(m, m-k)**k
        counts["first_pole_values"] += 1
    if any(not x for x in references.values()):
        return

    # Backward expectation with the literal physical horizon and death rates.
    future = {d: unit for d in range(k+1)}
    for s in range(k, 0, -1):
        current = {s: future[s]}
        for d in range(s-1, -1, -1):
            scale = QQ(m*n*(s-d), k*(b+s)*(m-d))
            current[d] = ((m-s)*future[d] + (s-d)*current[d+1]) / ((m-d)*(1-scale*u))
        future = current
    no_death = unit
    for s, x in references.items():
        no_death *= (1-QQ(s, m))/x
    assert future[0] == no_death*reverse[k, k]
    counts["physical_event_flow"] += 1


def main():
    counts = Counter()
    directions = [QQ_I.zero, QQ_I.one, -QQ_I.one, QQ_I(0, 1), QQ_I(0, -1),
                  QQ_I(QQ(3, 5), QQ(4, 5)), QQ_I(-QQ(3, 5), QQ(4, 5))]
    for k in range(2, 10):
        for n in sorted({k, k+1, 2*k}):
            for m in sorted({n+1, 2*n, 5*n}):
                for direction in directions:
                    check_board(m, n, k, direction, counts)
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
