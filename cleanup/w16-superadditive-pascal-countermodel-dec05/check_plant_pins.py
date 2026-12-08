"""Exhaust all graphs, planted sets, and ordered disjoint pin pairs through order 5."""
from itertools import combinations, product


def common(rows, red, blue, full):
    mask = full & ~(red | blue)
    for i, row in enumerate(rows):
        if red >> i & 1:
            mask &= row
        if blue >> i & 1:
            mask &= ~row
    return mask


def check(n):
    edges = list(combinations(range(n), 2))
    full = (1 << n) - 1
    pins = [(sum(1 << i for i, c in enumerate(a) if c == 1),
             sum(1 << i for i, c in enumerate(a) if c == 2))
            for a in product(range(3), repeat=n)]
    checked = strict = tight = 0
    for bits in range(1 << len(edges)):
        rows = [0] * n
        for j, (u, v) in enumerate(edges):
            if bits >> j & 1:
                rows[u] |= 1 << v
                rows[v] |= 1 << u
        old = [common(rows, r, b, full) for r, b in pins]
        for plant in range(1 << n):
            new = [row | (plant & ~(1 << i)) if plant >> i & 1 else row
                   for i, row in enumerate(rows)]
            for i, row in enumerate(new):
                assert not (row >> i & 1)
                if plant >> i & 1:
                    assert (row & plant) == (plant & ~(1 << i))
                for j in range(n):
                    assert (row >> j & 1) == (new[j] >> i & 1)
            for (r, b), before in zip(pins, old):
                after = common(new, r, b, full)
                assert (after ^ before) & ~plant == 0
                assert after.bit_count() <= before.bit_count() + (plant & ~(r | b)).bit_count()
                if not (r & plant) or (b & plant):
                    assert after & ~before == 0
                checked += 1
                strict += after.bit_count() > before.bit_count()
                budget = (plant & ~(r | b)).bit_count()
                tight += (budget > 0 and after.bit_count() == before.bit_count() + budget)
    return checked, strict, tight


if __name__ == '__main__':
    total = [0, 0, 0]
    for n in range(1, 6):
        vals = check(n)
        print(n, *vals)
        total = [a+b for a,b in zip(total, vals)]
    print('PASS', *total)
