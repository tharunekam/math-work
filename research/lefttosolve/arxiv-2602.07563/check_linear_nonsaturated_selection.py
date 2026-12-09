"""Exact physical, selection, and connected-partition comparisons (Python 3, SymPy)."""
from collections import Counter, defaultdict
from itertools import combinations, product

from sympy import QQ, QQ_I

ONE = QQ_I.one
ZERO = QQ_I.zero


def subsets(mask):
    sub = mask
    while sub:
        yield sub
        sub = (sub - 1) & mask
    yield 0


def connected_weight(edges, mask):
    """Sum unnormalized, connected edge-set weights on at most three vertices."""
    total = ZERO
    pairs = list(edges)
    root = mask & -mask
    for chosen in range(1 << len(pairs)):
        reached = root
        weight = ONE
        selected = []
        for i, edge in enumerate(pairs):
            if chosen >> i & 1:
                weight *= edges[edge]
                selected.append(edge)
        old = -1
        while reached != old:
            old = reached
            for edge in selected:
                if edge & reached:
                    reached |= edge
        if reached == mask:
            total += weight
    return total


def check_case(m, n, k, u, counts):
    a = k*(1-u)
    beta = QQ(n-k, n)
    tau = QQ(k, m)
    lam = [beta*e + QQ(k-e, k)*a for e in range(k)]
    prices = [tau*(1-QQ(e, n)) for e in range(k)]
    w = [u-price for price in prices]
    q = [r/wi for r, wi in zip(prices, w)]
    z0 = u/w[0]
    alpha = [[(q[j-1]-q[j])/z0 for j in range(1, i)] + [q[i-1]/z0]
             for i in range(1, k+1)]
    wt = defaultdict(lambda: ZERO)
    wt[0] = ONE
    poly = [ZERO for _ in range(k+1)]
    poly[0] = ONE
    for endpoints in product(*(range(i+1) for i in range(1, k+1))):
        ids = [i for i, j in enumerate(endpoints) if j]
        if not ids:
            continue
        mask = sum(1 << i for i in ids)
        form = ONE
        for i in ids:
            form *= -alpha[i][endpoints[i]-1]
        def moment(sub):
            out = ONE
            for e in range(k):
                p = sum(bool(sub >> i & 1) and endpoints[i] > e for i in ids)
                if p:
                    out *= lam[e]/(lam[e]+p*w[e])
            return out
        joint = moment(mask)
        poly[len(ids)] += form*joint
        counts["ordered_selections"] += 1
        # At the exact pole the complete normalized selection polynomial is one.
        if not a:
            assert not joint
            continue
        if len(ids) > 3:
            continue
        # Boolean multiplicative differences give every exact hyperedge weight.
        factors = {}
        submasks = sorted(subsets(mask), key=int.bit_count)
        for sub in submasks:
            item = moment(sub)
            for other in subsets(sub):
                if other != sub:
                    item /= factors[other]
            factors[sub] = item
        edges = {sub: val - 1 for sub, val in factors.items() if sub.bit_count() >= 2}
        singles = form
        for i in ids:
            singles *= factors[1 << i]
        wt[mask] += singles*connected_weight(edges, mask)
        counts["connected_selections"] += 1

    # Enumerate disjoint polymers of size at most three by their least site.
    y = {0: [ONE] + [ZERO for _ in range(k)]}
    for free in range(1, 1 << k):
        root = free & -free
        coeffs = y[free ^ root].copy()
        for sub in subsets(free):
            deg = sub.bit_count()
            if not sub & root or deg > 3:
                continue
            for r, prev in enumerate(y[free ^ sub][:k+1-deg]):
                coeffs[r+deg] += wt[sub]*prev
        y[free] = coeffs
    assert poly[:4] == y[(1 << k)-1][:4]
    counts["truncated_coefficients"] += min(k, 3)+1

    # Independently solve the physical queue using horizon and death rates.
    if a:
        future = {d: ONE for d in range(k+1)}
        no_death = ONE
        for s in range(k, 0, -1):
            current = {s: future[s]}
            for d in range(s-1, -1, -1):
                scale = QQ(m*n*(s-d), k*(n-k+s)*(m-d))
                current[d] = ((m-s)*future[d]+(s-d)*current[d+1])/((m-d)*(1-scale*u))
            no_death *= (1-QQ(s, m))/(1-QQ(n*s, k*(n-k+s))*u)
            future = current
        assert future[0] == no_death*z0**k*sum(poly, ZERO)
        counts["physical_event_flow"] += 1
    else:
        assert poly == [ONE] + [ZERO for _ in range(k)]
        counts["pole_endpoints"] += 1


def main():
    counts = Counter()
    for k in (2, 3, 4):
        for n, m in [(k+1, 5*k), (2*k, 8*k), (5*k, 13*k)]:
            for u in (ONE, QQ_I(QQ(1, 2), QQ(1, 4)),
                      QQ_I(QQ(399, 400), QQ(1, 200)),
                      QQ_I(QQ(63, 65), QQ(16, 65))):
                check_case(m, n, k, u, counts)
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
