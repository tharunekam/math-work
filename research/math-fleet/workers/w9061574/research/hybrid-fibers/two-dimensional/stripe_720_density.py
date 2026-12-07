"""Replay the exact two-dimensional and all-vertical-column densities for the 720 stripe."""
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path
from runpy import run_path
import json


def prime_powers(n):
    powers = {}
    f = 2
    while f * f <= n:
        if n % f == 0:
            a = 1
            while n % f == 0:
                n //= f
                a *= f
            powers[f] = a
        f += 1
    if n > 1:
        powers[n] = n
    return powers


def active_rays(rows, k, l):
    """Restrict full characters to (k+4320u, l+4320v)."""
    rays = []
    for p, e, a, b, c, g in rows:
        aa, bb = 4320*a, 4320*b
        f = gcd(e, gcd(aa, bb))
        residue = (c - a*k - b*l) % e
        if residue % f:
            continue
        d = e // f
        rays.append((d, aa//f % d, bb//f % d, residue//f))
    return rays


def minimal(masks):
    """Discard supersets: fewer surviving fiber tests makes avoidance easier."""
    if 0 in masks:
        return (0,)
    result = []
    for mask in sorted(set(masks)):
        if all(mask & other != other for other in result):
            result.append(mask)
    return tuple(result)


def coordinates(rays, columns):
    """For each primary CRT coordinate, tabulate fiber-compatibility masks."""
    primary = [prime_powers(ray[0]) for ray in rays]
    primes = {p for factors in primary for p in factors}
    whole = (1 << len(rays)) - 1
    coordinates = {}
    for p in sorted(primes):
        n = max(factors.get(p, 1) for factors in primary)
        base, predicates = whole, []
        for i, (factors, (_, a, b, c)) in enumerate(zip(primary, rays, strict=True)):
            h = factors.get(p, 1)
            if h == 1:
                continue
            bit = 1 << i
            base ^= bit
            predicates.append((h, a % h, b % h, c % h, bit))
        table = Counter()
        for u in range(n):
            options = []
            for v in range(n):
                bits = base
                for h, a, b, c, bit in predicates:
                    if (a*u + b*v - c) % h == 0:
                        bits |= bit
                options.append(bits)
            if columns:
                table[minimal(options)] += 1
            else:
                table.update(options)
        coordinates[p] = (n, table)
    return coordinates


def uncovered_area(rays):
    if any(d == 1 for d, *_ in rays):
        return Fraction(0)
    masks = coordinates(rays, columns=False)
    states = Counter({(1 << len(rays)) - 1: 1})
    processed = 1
    while masks and states:
        # Choose coordinates with many newly completed tests first.
        def score(p):
            n, table = masks[p]
            ready = sum(1 << i for i, (d, *_rest) in enumerate(rays)
                        if (processed*n) % d == 0)
            newly = sum(processed % d != 0 and (processed*n) % d == 0
                        for d, *_rest in rays)
            count = len(table) if len(states) > 1 else sum(not (x & ready) for x in table)
            return (Fraction(count, (1 + newly)**2), p)
        p = min(masks, key=score)
        n, table = masks.pop(p)
        processed *= n
        ready = sum(1 << i for i, (d, *_rest) in enumerate(rays) if processed % d == 0)
        next_states = Counter()
        for live, weight in states.items():
            for mask, multiplicity in table.items():
                remain = live & mask
                if not remain & ready:
                    next_states[remain] += weight*multiplicity
        states = next_states
    if not states:
        return Fraction(0)
    assert set(states) == {0}
    return Fraction(states[0], processed**2)


def uncovered_columns(groups):
    """Count horizontal u for which some choice of vertical residue and v escapes."""
    rays, initial = [], []
    for group in groups:
        if any(d == 1 for d, *_ in group):
            continue
        initial.append(((1 << len(group)) - 1) << len(rays))
        rays.extend(group)
    if not initial:
        return Fraction(0)
    masks = coordinates(rays, columns=True)
    order = [p for p in (17, 19, 13, 11, 7, 5, 3, 2) if p in masks]
    order.extend(sorted(masks.keys() - set(order)))
    states = Counter({minimal(initial): 1})
    processed = 1
    for p in order:
        n, table = masks[p]
        processed *= n
        ready = sum(1 << i for i, (d, *_rest) in enumerate(rays) if processed % d == 0)
        next_states = Counter()
        for past, weight in states.items():
            for options, multiplicity in table.items():
                surviving = {x & y for x in past for y in options if not ((x & y) & ready)}
                if surviving:
                    next_states[minimal(surviving)] += weight*multiplicity
        states = next_states
    assert all(state == (0,) for state in states)
    return Fraction(states[(0,)], processed)


def audit():
    here = Path(__file__).resolve().parent
    base = run_path(str(here / "stripe_720_4312.py"))
    data = json.loads((here / "stripe-720-density.json").read_text())
    rows = data["rows"]
    lookup = {row[0]: row for row in rows}
    assert len(lookup) == len(rows)
    for name in ("ordinary", "broad", "middle", "last"):
        assert all(lookup[row[0]] == row for row in base["data"][name])
    m, modulus = 1, 6
    for p, e, a, b, c, g in rows:
        assert p > 1 and 0 <= c < e and gcd(p, modulus) == 1
        assert pow(g, a, p) == 2 and pow(g, b, p) == 3 and pow(g, e, p) == 1
        target = -pow(g, -c, p) % p
        m += modulus*((target-m)*pow(modulus, -1, p) % p)
        modulus *= p
    assert str(m) == data["seed"] and str(modulus) == data["modulus"]
    assert m > max(lookup) and m % 6 == 1
    k_exceptions = base["data"]["exceptions"]
    bad_area, bad_columns = Fraction(0), Fraction(0)
    for k in k_exceptions:
        groups = []
        for l in range(0, 4320, 720):
            rays = active_rays(rows, k, l)
            bad = uncovered_area(rays)
            if bad:
                groups.append(rays)
                bad_area += bad
        bad_columns += uncovered_columns(groups)
    area = 1 - bad_area/25920
    columns = 1 - bad_columns/4320
    assert str(area) == data["joint"] and str(columns) == data["columns"]
    gap = data["example"]
    k, l = gap["k"], gap["l"]
    alpha_mod = pow(2, k, modulus)*pow(3, l, modulus) % modulus
    assert gcd(1 + alpha_mod*m, modulus) == 1
    print("Uncovered exponent pair and progression gcd", k, l, 1)
    print(len(rows), "pairwise coprime row moduli")
    print("Covered exponent pairs on l=720t:", area)
    print("Horizontal exponents covered for every t:", columns)


if __name__ == "__main__":
    audit()
