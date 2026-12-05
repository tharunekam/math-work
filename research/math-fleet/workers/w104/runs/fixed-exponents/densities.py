"""Exact densities over all positive extension degrees for each fixed odd exponent."""
import json
from fractions import Fraction
from math import lcm
from pathlib import Path

from verify_periods import degree_spectrum


def prime_orders(d):
    remaining = d
    p = 3
    orders = []
    while p <= remaining:
        if remaining % p == 0:
            while remaining % p == 0:
                remaining //= p
            r = 1
            x = 2 % p
            while x != 1:
                x, r = (2*x) % p, r+1
            orders.append(r)
        p += 2
    return orders


def avoidance_density(periods):
    # Sum indicator products, collecting coincident least common multiples.
    coefficients = {2: 1}
    relevant = []
    for period in sorted(set(periods)):
        if any(period % prior == 0 for prior in relevant):
            continue
        relevant.append(period)
        previous = dict(coefficients)
        for old, count in previous.items():
            nxt = lcm(old, period)
            coefficients[nxt] = coefficients.get(nxt, 0) - count
        coefficients = {key: count for key, count in coefficients.items() if count}
    return sum(Fraction(coefficient, modulus) for modulus, coefficient in coefficients.items())


def density_record(d):
    extra = [r for r in degree_spectrum(d) if r > 2]
    orders = prime_orders(d)
    period = lcm(2, *orders, *extra)
    unit = avoidance_density(orders)
    four = avoidance_density(orders + extra)
    bad = unit - four
    assert four > 0 and bad >= 0 and four >= Fraction(1, period)
    # Verify the period directly when a full residue scan is modest.
    if period <= 50000:
        even_residues = range(2, period+1, 2)
        allowed = [n for n in even_residues if not any(n % s == 0 for s in orders)]
        good = [n for n in allowed if not any(n % r == 0 for r in extra)]
        assert Fraction(len(good), period) == four and Fraction(len(allowed), period) == unit
    return dict(period=period, unit_even=str(unit), unit_even_fiber_four=str(four),
                among_unit_even_obstructed=str(bad/unit))


if __name__ == '__main__':
    path = Path(__file__).parent
    rows = json.loads((path/'one-fiber-1023.json').read_text())
    records = {d: density_record(int(d)) for d in rows}
    for d, row in records.items():
        assert (row['among_unit_even_obstructed'] == '0') == (rows[d]['first_even_unit_degree'] is None)
    print(json.dumps(records, indent=2))
