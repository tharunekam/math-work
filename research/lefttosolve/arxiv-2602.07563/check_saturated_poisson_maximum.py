"""Independent exact checks of the saturated pole normalization and random support split."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, prod


def queue_value(k, m, u):
    previous = {0: F(1)}
    for s in range(1, k + 1):
        hold = s * (1 - u)
        price = F(s, m)
        row = {0: F(1)}
        for d in range(1, s + 1):
            row[d] = (
                (1 - F(d, s)) * hold * previous.get(d, 0)
                + price * d * row[d - 1]
            ) / (hold + d * (u - price))
        previous = row
    return (1 - F(k, m))**k * sum(comb(k, d) * previous[d] for d in previous)


def maximum_gap_value(k, m, u):
    # Descending iid Exp(q) heights have independent gaps Exp(j*q).
    # At gap g, X'=X exp(-a*g) with X=exp(-D(M_j)).
    # B'=exp(-delta*g) B + c[exp(-a*g)-exp(-delta*g)] X.
    tau, delta = F(k, m), 1 - u
    polynomial = {(1, 0): F(1)}
    collision_count = 0
    for j in range(k - 1, 0, -1):
        rate, a = j * (1 - tau), F(j, m)
        updated = defaultdict(F)
        collision_count += delta == a
        for (p, q), coefficient in polynomial.items():
            for i in range(p + 1):
                r = p - i
                if delta == a:
                    # Continuous collision value B'=exp(-a*g)[B+u*a*g*X].
                    moment = (u * a)**r * factorial(r) * rate / (rate + (p+q)*a)**(r+1)
                else:
                    c = delta * (a - 1) / (a - delta)
                    moment = c**r * sum(
                        comb(r, v) * (-1)**(r-v) * rate /
                        (rate + (p-v)*delta + (q+v)*a)
                        for v in range(r+1)
                    )
                updated[i+1, q+r] += coefficient * comb(p, i) * moment
        polynomial = updated
    # The highest receiver has X_1=B_1=1, and the bottom gap is unused.
    return sum(polynomial.values()), collision_count


def subsets(values):
    values = tuple(values)
    for size in range(len(values) + 1):
        yield from combinations(values, size)


def support_checks(k):
    # At fixed heights and realized lists the identity is algebraic in the marks;
    # use exact rational height powers to exercise it without numerical exponentials.
    horizon, scale, u = 4, F(6, 7), F(5, 7)
    sites = set(range(k))
    checks = 0
    for high_tuple in subsets(sites):
        high = set(high_tuple)
        height = {i: (horizon + 1 + i % 3 if i in high else 1 + i % horizon) for i in sites}
        high_points = {i: [((i+1) % k, height[i]), ((2*i+1) % k, horizon+1)]
                       for i in high}
        low_lists = {j: [((j+1) % k, 3), ((3*j+2) % k, 4), (j, 2)] for j in sites}
        high_max = {j: max((s for pts in high_points.values() for receiver, s in pts
                             if receiver == j), default=0) for j in sites}
        low_max = {j: max((s for donor, s in low_lists[j] if height[donor] >= s), default=0)
                   for j in sites}
        def mark(j, score):
            return u * scale**(score - height[j]) if score > height[j] else F(1)
        actual = prod(mark(j, max(low_max[j], high_max[j])) for j in sites)
        hsup = {i: {i} | {j for j, s in high_points[i]} for i in high}
        covered = set().union(*hsup.values())
        expansion = F(0)
        for selected_tuple in subsets(sites - covered):
            selected = set(selected_tuple)
            supports = dict(hsup)
            supports.update({j: {j} | {i for i, s in low_lists[j]} for j in selected})
            weight = prod(mark(j, high_max[j]) for j in covered)
            weight *= prod(mark(j, low_max[j]) - 1 for j in selected)
            remaining = set(supports)
            comp_product = F(1)
            while remaining:
                cluster = {remaining.pop()}
                labels = set().union(*(supports[i] for i in cluster))
                while neighbors := {i for i in remaining if supports[i] & labels}:
                    remaining -= neighbors
                    cluster |= neighbors
                    labels |= set().union(*(supports[i] for i in neighbors))
                high_labels = set().union(*(hsup[i] for i in cluster & high))
                comp_product *= prod(mark(j, high_max[j]) for j in high_labels)
                comp_product *= prod(mark(j, low_max[j]) - 1 for j in cluster & selected)
            assert comp_product == weight
            expansion += weight
            checks += 1
        assert expansion == actual
    return checks


def main():
    physical = collisions = support_terms = 0
    for k in range(1, 9):
        for m in sorted({k+1, k+2, 2*k+1, 3*k}):
            for u in sorted({F(0), F(1, 5), F(2, 3), F(1), *(1-F(j, m) for j in range(1,k))}):
                value, ncollisions = maximum_gap_value(k, m, u)
                assert value == queue_value(k, m, u), (k, m, u, value)
                physical += 1
                collisions += ncollisions
        support_terms += support_checks(k)
    print("physical rational identities:", physical)
    print("coincident-rate gap integrations:", collisions)
    print("fixed-record support factorizations:", support_terms)


if __name__ == "__main__":
    main()
