"""Verify finite positive-gap prices and every archived room without a numerical optimizer."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from shifted_height_three import data, segments, replay as uniform_price_rows

HERE = Path(__file__).resolve().parent


def possible_patterns(allowed, diameter):
    """Relative sorted point sets are translated to start at zero."""
    allowed = set(allowed)
    def go(points, spent):
        yield points, spent
        for end in range(points[-1] + 1, diameter):
            new = [end - x for x in points]
            if all(g in allowed and spent[g] < 2 for g in new):
                yield from go(points + [end], spent + Counter(new))
    return go([0], Counter())


def check_row(s, row):
    width, diameter, scale = (row[k] for k in ('width', 'diameter', 'scale'))
    assert min(width, diameter, scale) > 0
    prices = {int(g): int(p) for g, p in row['prices'].items()}
    _, forbidden = data(s)
    allowed = set(range(1, diameter)) - set(forbidden)
    assert set(prices) <= allowed and all(p >= 0 for p in prices.values())
    possible = Counter()
    min_cost = {}
    for points, multiplicities in possible_patterns(allowed, diameter):
        k = len(points)
        possible[k] += 1
        cost = sum(count * prices.get(g, 0) for g, count in multiplicities.items())
        min_cost[k] = min(min_cost.get(k, cost), cost)
    levels = segments(s, width)
    counts = [n + diameter - 1 + sum(min(g, diameter - 1) for g in gaps)
              for n, gaps in levels] + [0]
    bin_cost = 0
    for j, (n, after) in enumerate(zip(counts, counts[1:]), 1):
        assert n >= after
        reward = max([0] + [scale * j * k - f for k, f in min_cost.items()])
        bin_cost += (n - after) * reward
    pair_cost = 2 * sum((diameter - g) * p for g, p in prices.items())
    numerator = bin_cost + pair_cost
    denominator = scale * diameter
    assert numerator < denominator * width
    return dict(width=width, diameter=diameter, scale=scale, patterns=dict(possible),
                minimum_price=min_cost, bin_cost=bin_cost, pair_cost=pair_cost,
                numerator=numerator, denominator=denominator, upper=numerator // denominator)


def replay():
    original = uniform_price_rows()
    choices = json.loads((HERE / 'geometry-height-three-prices.json').read_text())
    rows = {int(s): check_row(int(s), r) for s, r in choices.items()}
    new = {int(s): Fraction(row['revised']) for s, row in original['suffixes'].items()}
    old = {int(s): Fraction(row['archived']) for s, row in original['suffixes'].items()}
    for s in (19, 18, 17, 16):
        new[s] = new[s + 1] + Fraction(rows[s]['width'] + 2, 1 << s)
    for s in reversed(range(7, 16)):
        new[s] = new[s + 1] + old[s] - old[s + 1]
    assert all(new[s] <= old[s] for s in old)
    return dict(scope='height-three replacement with per-gap prices and local center patterns',
                rows=rows, suffixes={s: dict(revised=str(new[s]), archived=str(old[s])) for s in old})


if __name__ == '__main__':
    print(json.dumps(replay(), indent=2))
