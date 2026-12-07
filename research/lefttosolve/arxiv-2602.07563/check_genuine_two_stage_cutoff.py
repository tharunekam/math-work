"""Exact non-flat matching suffix integral against the physical first-event recursion."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb


def variable_suffix(g, n, a, alive):
    """Two-stage beta/polymer integral including all repeated interaction events."""
    lam = 1 / (1 - a)
    mark = a * lam / (n - 1)
    x = lam * g
    # A flat-censored initial site reweighted until the later ordinary birth S.
    # Monomials are q^p exp(-t S), with the initial lambda factor pulled out.
    site = [(0, F(0), 1 / (1 - mark)),
            (0, 1 - mark, -mark / (1 - mark)),
            (1, -mark, -a)]
    # The sole ordinary donor first contributes lambda exp(-lambda S)(1-aq exp S).
    terms = {(0, lam): lam, (1, lam - 1): -a * lam}
    for _ in range(alive):
        expanded = defaultdict(F)
        for (p, t), coefficient in terms.items():
            for i, h, weight in site:
                expanded[p + i, t + h] += coefficient * weight
        terms = expanded
    # Integrate q from zero to exp(-S), then S from zero to infinity.
    integral = sum(weight / ((x + p) * (t + x + p)) for (p, t), weight in terms.items())
    return g * (g + 1) * lam ** (alive + 2) * integral


def queue(k, m, n, a):
    @lru_cache(None)
    def value(j, alive):
        horizon = m - j
        price = a * n / (n - k + j)
        after = value(j + 1, alive + 1) if j < k else 1
        before = alive * value(j, alive - 1) if alive else 0
        return (horizon * after + before) / (horizon + alive * (1 - price))
    return value


def prefix_counts(k, m, n, a, stop):
    counts = {0: F(1)}
    for j in range(1, stop + 1):
        horizon = m - j
        price = a * n / (n - k + j)
        at_stage = defaultdict(F, {s + 1: weight for s, weight in counts.items()})
        counts = defaultdict(F)
        for s in reversed(range(j + 1)):
            holding = horizon + s * (1 - price)
            counts[s] += at_stage[s] * horizon / holding
            if s:
                at_stage[s - 1] += at_stage[s] * s / holding
    return counts


if __name__ == '__main__':
    conditional = full = 0
    for k in range(2, 8):
        for g in range(1, 4):
            for n in range(k, k + 4):
                for a in [F(-1, 7), F(0), F(1, 30), F(2, 15)]:
                    m = k + g
                    qr = queue(k, m, n, a)
                    counts = prefix_counts(k, m, n, a, k - 2)
                    physical = F(0)
                    for s, weight in counts.items():
                        result = variable_suffix(g, n, a, s + 1)
                        assert result == qr(k - 1, s + 1)
                        conditional += 1
                        physical += weight * result
                    assert physical == qr(1, 1)
                    full += 1
    print(f'{conditional} exact genuine conditional suffix and {full} full prefix-to-suffix physical comparisons')
