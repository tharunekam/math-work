"""Independent rank-three menu coverage by exact open-interval sweeping.

Each ordered two-dimensional cone is parametrized by its two rays. Completeness
of those untrusted rays is checked using bounding order facets. No producer
module, arrangement-ray calculation, or bitmask feasibility filter is imported.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
import hashlib
import json
from math import gcd
from pathlib import Path
import time

ROOT = Path(__file__).resolve().parents[1]
UNITS = [tuple(int(i == j) for i in range(5)) for j in range(5)]
GAPS = [UNITS[0]] + [tuple(a - b for a, b in zip(UNITS[i], UNITS[i - 1]))
                         for i in range(1, 5)]
TRIPLES = [v for v in product((-1, 0, 1), repeat=5)
           if sum(x != 0 for x in v) == 3 and next(x for x in v if x) == 1]
FULLS = [tuple(2 * x - 1 for x in UNITS[4])] + [
    tuple(2 * (a + b) - 1 for a, b in zip(UNITS[i], UNITS[j]))
    for i, j in [(0, 4), (1, 4), (2, 4), (3, 4), (2, 3)]]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def orient(v):
    return v if next((x for x in v if x), 0) >= 0 else tuple(-x for x in v)


def primitive(v):
    g = gcd(*v)
    return orient(tuple(x // g for x in v)) if g else v


def rank(rows):
    rows = list(set(rows))
    count = 0
    for column in range(5):
        pivot = next((i for i in range(count, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[count], rows[pivot] = rows[pivot], rows[count]
        p = rows[count]
        for i in range(count + 1, len(rows)):
            if rows[i][column]:
                rows[i] = primitive(tuple(p[column] * x - rows[i][column] * y
                                          for x, y in zip(rows[i], p)))
        count += 1
    return count


def verify_cone(h, rays):
    assert len(h) == 3 and rank(h) == 3
    assert len(rays) == 2 and rank(rays) == 2
    assert all(dot(equation, ray) == 0 for equation in h for ray in rays)
    gaps = [(dot(gap, rays[0]), dot(gap, rays[1])) for gap in GAPS]
    assert all(x >= 0 and y >= 0 and x + y > 0 for x, y in gaps)
    # These facets force both coefficients of an ordered vector to be nonnegative.
    assert any(x == 0 and y > 0 for x, y in gaps)
    assert any(y == 0 and x > 0 for x, y in gaps)
    assert all(gcd(*ray) == 1 for ray in rays)
    # Confirm that the unit forms are dissociated on this two-parameter space.
    sums = [(0, 0)]
    for unit in UNITS:
        v = tuple(dot(unit, ray) for ray in rays)
        sums += [(x + v[0], y + v[1]) for x, y in sums]
    assert len(set(sums)) == 32


def menu(rays):
    def value(v):
        return tuple(dot(v, ray) for ray in rays)
    classes = defaultdict(list)
    for v in TRIPLES:
        classes[orient(value(v))].append(v)
    units = {orient(value(v)) for v in UNITS}
    result = []
    for key, group in classes.items():
        if not any(key) or key in units:
            continue
        v = group[0]
        common = set.intersection(*({i for i, x in enumerate(w) if x} for w in group))
        if len(group) == 1:
            last = max(i for i, x in enumerate(v) if x)
            if v[last] != -1 or any(x < 0 for x in v[:last]):
                continue
        equations = []
        for w in group[1:]:
            sign = 1 if value(v) == value(w) else -1
            equations.append(primitive(tuple(x - sign * y for x, y in zip(v, w))))
        result.append({'vector': v, 'bound': min(common) if common else None,
                       'equations': equations, 'kind': 'triple', 'class': group})
    for v in FULLS:
        key = orient(value(v))
        if key not in units and key not in classes:
            result.append({'vector': v, 'bound': 0, 'equations': [],
                           'kind': 'full', 'class': [v]})
    return result


def admissible_interval(item, rays):
    lower, upper = Fraction(0), Fraction(1)
    if item['bound'] is None:
        return lower, upper
    v = item['vector']
    for sign in (-1, 1):
        form = tuple(a + sign * b for a, b in zip(UNITS[item['bound']], v))
        first, last = (dot(form, ray) for ray in rays)
        slope = last - first
        if slope == 0:
            if first <= 0:
                return None
        elif slope > 0:
            lower = max(lower, Fraction(-first, slope))
        else:
            upper = min(upper, Fraction(-first, slope))
    return (lower, upper) if lower < upper else None


def main():
    flatpath = ROOT / 'theory/rank3-flats.json'
    cellpath = ROOT / 'theory/rank3-cells.json'
    flats = json.loads(flatpath.read_text())
    expected = {entry['flat']: {tuple(c) for c in entry['choices']}
                for entry in json.loads(cellpath.read_text())}
    results = []
    chambers_checked = 0
    large_active_sets = 0
    start = time.monotonic()
    for index, flat in enumerate(flats):
        h, rays = [tuple(v) for v in flat['basis']], [tuple(v) for v in flat['rays']]
        verify_cone(h, rays)
        labels = menu(rays)
        intervals = [admissible_interval(item, rays) for item in labels]
        endpoints = sorted({Fraction(0), Fraction(1)} |
                           {x for interval in intervals if interval for x in interval})
        candidates = set()
        active_sets = set()
        for left, right in zip(endpoints, endpoints[1:]):
            point = (left + right) / 2
            active = tuple(i for i, interval in enumerate(intervals)
                           if interval and interval[0] < point < interval[1])
            chambers_checked += 1
            if len(active) >= 13:
                active_sets.add(active)
        large_active_sets += len(active_sets)
        for active in active_sets:
            for chosen in combinations(active, 13):
                equations = [row for i in chosen for row in labels[i]['equations']]
                if rank(equations) == 3:
                    candidates.add(chosen)
        assert candidates == expected.get(index, set()), (index, candidates, expected.get(index))
        if candidates:
            results.append({'flat': index, 'choices': sorted(candidates),
                            'selected_form_keys': [
                                [{'kind': labels[i]['kind'], 'class': labels[i]['class']}
                                 for i in chosen] for chosen in sorted(candidates)]})
    assert len(flats) == 19346 and len(results) == 6
    result = {'flats_checked': len(flats), 'chambers_checked': chambers_checked,
              'large_active_sets': large_active_sets, 'eligible_menus': sum(len(r['choices']) for r in results),
              'every_selected_menu_matches': True, 'seconds': time.monotonic() - start,
              'whole_problem_solved': False,
              'hashes': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                         for p in [Path(__file__), flatpath, cellpath]}, 'results': results}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
