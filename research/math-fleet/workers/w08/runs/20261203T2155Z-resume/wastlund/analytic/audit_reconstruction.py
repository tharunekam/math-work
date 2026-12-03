"""Exact arithmetic consistency checks; requires Python 3.10+ only."""
from fractions import Fraction as Q
from math import prod


def ghost(k, m, n, t):
    """Published equation (9) plus its separate d=0 case."""
    prev = {0: Q(1)}
    for i in range(1, k + 1):
        a = m - i
        q = t / (n - k + i)
        row = {}
        for d in range(i, 0, -1):
            row[d] = (
                prev.get(d - 1, 0) / Q(a + d)
                + prev.get(d, 0)
                + (d + 1) * q * row.get(d + 1, 0)
            ) / (1 - d * q / (a + d))
        row[0] = prev[0] + q * row[1]
        prev = row
    return prev[0]


def paths(k, m, tilt):
    """Enumerate all event histories from their unnormalized rates."""
    def walk(i, j):
        if i == k + 1:
            return Q(1)
        horizon = m - i
        if j == 0 and horizon == 0:
            return Q(1)  # the final zero-population state never jumps
        denom = horizon + j * (1 - tilt[i - 1])
        stop = horizon * walk(i + 1, j + 1) if horizon else 0
        death = j * walk(i, j - 1) if j else 0
        return (stop + death) / denom
    return walk(1, 1)


def audit():
    matching = marginal = ratio = 0
    for m in range(1, 11):
        for k in range(1, min(7, m) + 1):
            for s in (Q(-2, 3), Q(1, 7)):
                exact = prod(Q(m-k+j) / (m-k+j*(1-s)) for j in range(1, k+1))
                assert paths(k, m, [s] * k) == exact
                marginal += 1
            for n in sorted({k, m, m + 2}):
                for u in (Q(-2, 3), Q(0), Q(6, 7)):
                    t = u*Q(m*n, k)
                    q = [t/(n-k+i) for i in range(1,k+1)]
                    assert ghost(k, m, n, t) == paths(k, m, q)
                    matching += 1
                if m == k:
                    continue
                for i in range(1, k+1):
                    a = Q(n*i, k*(n-k+i))
                    for d in range(i+1):
                        b = a*Q((i-d)*m,i*(m-d))
                        assert 0 <= b <= a <= 1
                        assert a-b <= Q(d,i)
                        if d:
                            assert 1/(1-b) <= Q(i*(m-d),d*(m-i))
                        for cosine in (Q(-1), Q(-3,5), Q(0), Q(4,5), Q(1)):
                            assert (1+a*a-2*a*cosine)*(1+b)**2 <= (1+b*b-2*b*cosine)*(1+a)**2
                            ratio += 1
    print(f"Exact path/ghost identities: {matching}")
    print(f"Exact path/marginal product identities: {marginal}")
    print(f"Paired-holding unit-circle inequalities: {ratio}")
    print("PASS")


if __name__ == "__main__":
    audit()
