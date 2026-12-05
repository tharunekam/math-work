"""Exact cyclic primorial gaps and empty-window frequencies; Python 3.11+ and NumPy."""
import argparse
import csv
import json
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from math import gcd, prod
from pathlib import Path

import numpy as np

PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
ALPHAS = tuple(Fraction(s) for s in ('1/32','1/16','1/8','1/4','3/8','7/16','1/2','3/4','1'))
HERE = Path(__file__).resolve().parent


def sieve_units(primes):
    period = prod(primes)
    keep = np.ones(period, dtype=bool)
    for prime in primes:
        keep[::prime] = False
    return np.flatnonzero(keep)


def histogram(vector):
    counts = np.bincount(vector)
    return Counter({i: int(n) for i, n in enumerate(counts) if n})


def circular_histograms(units, period):
    gaps = np.diff(np.append(units, int(units[0]) + period))
    return (histogram(gaps), histogram(gaps + np.roll(gaps, 1)),
            histogram(gaps + np.roll(gaps, 1) + np.roll(gaps, 2)))


def streamed_last_prime(primes):
    prime = primes[-1]
    base = prod(primes[:-1])
    units = sieve_units(primes[:-1])

    def kept(block):
        shifted = units + block * base
        return shifted[shifted % prime != 0]

    previous = kept(prime - 1)[-3:] - prime * base
    single, adjacent, triple = Counter(), Counter(), Counter()
    for block in range(prime):
        points = np.concatenate((previous, kept(block)))
        single.update(histogram(points[3:] - points[2:-1]))
        adjacent.update(histogram(points[3:] - points[1:-2]))
        triple.update(histogram(points[3:] - points[:-3]))
        previous = points[-3:].copy()
    return single, adjacent, triple


def lift(single, adjacent, p):
    if any(length % p == 0 for length in single):
        raise ValueError('A pair of adjacent units can be deleted in the same copy')
    return Counter({g: (p - 2) * single[g] + adjacent[g]
                    for g in single.keys() | adjacent.keys()
                    if (p - 2) * single[g] + adjacent[g]})


def lift_pairs(single, adjacent, triple, p):
    if any(length % p == 0 for length in single.keys() | adjacent.keys()):
        raise ValueError('An old span of one or two gaps can contain endpoints removed together')
    return Counter({g: (p - 3) * adjacent[g] + 2 * triple[g]
                    for g in adjacent.keys() | triple.keys()
                    if (p - 3) * adjacent[g] + 2 * triple[g]})


def independent_counts(period):
    """GCD scan with a running window of forbidden starts; independent of gap summation."""
    flags = [gcd(i, period) != 1 for i in range(period)]
    previous = flags[:]
    counts = [period]
    h = 1
    while any(previous):
        counts.append(sum(previous))
        previous = [v and flags[(i + h) % period] for i, v in enumerate(previous)]
        h += 1
    return counts + [0]


def check_histograms(x, period, phi, single, adjacent):
    assert sum(single.values()) == phi
    assert sum(g * n for g, n in single.items()) == period
    if x >= 2:
        assert all(g % 2 == 0 for g in single)
    if adjacent is not None:
        assert sum(adjacent.values()) == phi
        assert sum(g * n for g, n in adjacent.items()) == 2 * period
    e = [sum(max(0, g-h)*n for g, n in single.items()) for h in range(max(single)+2)]
    assert e[0] == period and e[1] == period-phi
    assert e[max(single)-1] == single[max(single)] and e[-2:] == [0, 0]
    for h in range(max(single)):
        assert e[h]-e[h+1] == sum(n for g,n in single.items() if g>h)
        assert e[h]-2*e[h+1]+e[h+2] == single[h+1]
    if x <= 13:
        assert e[:-1] == independent_counts(period)
    return e


def compute():
    rows = {}
    prev_single = prev_pair = prev_triple = None
    for i, x in enumerate((1,) + PRIMES):
        primes = PRIMES[:i]
        period, phi = prod(primes), prod(p-1 for p in primes)
        if x <= 19:
            single, pair, triple = circular_histograms(sieve_units(primes), period)
            method = 'direct GCD-equivalent sieve of one cyclic period'
        elif x == 23:
            single, pair, triple = streamed_last_prime(primes)
            method = '23 consecutive sieved copies of the 19 wheel, with both cyclic joins'
        else:
            single = lift(prev_single, prev_pair, x)
            pair = lift_pairs(prev_single, prev_pair, prev_triple, x) if x == 29 else None
            triple = None
            method = f'exact gap lift from the {primes[-2]} wheel and its two-gap sums'
        if prev_single is not None and x <= 23:
            assert lift(prev_single, prev_pair, x) == single
            if x >= 3:
                assert lift_pairs(prev_single, prev_pair, prev_triple, x) == pair
        empty = check_histograms(x, period, phi, single, pair)
        rows[x] = dict(period=period, phi=phi, mean_gap=str(Fraction(period,phi)), longest_gap=max(single),
                       method=method, gaps=dict(sorted(single.items())), empty=empty)
        if pair is not None:
            rows[x]['adjacent_gap_sums'] = dict(sorted(pair.items()))
        if triple is not None:
            assert sum(triple.values()) == phi and sum(g*n for g,n in triple.items()) == 3*period
            rows[x]['three_gap_sums'] = dict(sorted(triple.items()))
        prev_single, prev_pair, prev_triple = single, pair, triple
    return rows


def positive_rate(n, q, x):
    if n == 0:
        return 'inf'
    if n == q:
        return '0'
    return format((Decimal(q)/n).ln()/x, '.10f')


def make_grid(rows):
    alpha_grid, int_grid = [], []
    for x in range(2, 32):
        p = max(k for k in rows if k<=x)
        r = rows[p]
        q = r['period']
        def count(h):
            return r['empty'][h] if h < len(r['empty']) else 0
        for alpha in ALPHAS:
            with localcontext() as ctx:
                ctx.prec = 64
                h = int(Decimal(x) * Decimal(x).ln() * alpha.numerator / alpha.denominator)
            with localcontext() as ctx:
                ctx.prec = 96
                assert h == int(Decimal(x) * Decimal(x).ln() * alpha.numerator / alpha.denominator)
                n = count(h)
                alpha_grid.append([x,p,str(alpha),h,n,q,format(Decimal(n)/q,'.12g'),positive_rate(n,q,x)])
        for k in (2,3,4):
            for j in range(5):
                h = x * (x.bit_length()-1) // (8*k*(j+2))
                n = count(h)
                passed = (1 << x) * n**(1 << j) <= q**(1 << j)
                int_grid.append([x,p,k,j,h,n,q,int(passed)])
    return alpha_grid, int_grid


def write_csv(file, header, rows):
    with file.open('w', newline='') as out:
        writer = csv.writer(out, lineterminator='\n')
        writer.writerow(header)
        writer.writerows(rows)


def verify_direct(file, wheels):
    observed = {}
    with file.open() as stream:
        for row in csv.DictReader(stream):
            key = int(row['x']), int(row['span'])
            gap, count = int(row['gap']), int(row['count'])
            table = observed.setdefault(key, {})
            if gap in table or count <= 0:
                raise ValueError(f'Invalid direct scan row {row}')
            table[gap] = count
    expected = {(x, span): wheels[x][field] for x in (13, 17, 19, 23, 29)
                for span, field in ((1, 'gaps'), (2, 'adjacent_gap_sums'))}
    if observed != expected:
        raise ValueError('Independent full-period single or two-gap frequencies disagree')
    print('Independent full-period single/two-gap scans agree for x=13,17,19,23,29.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, default=HERE)
    parser.add_argument('--direct', type=Path, help='compare an independent native scan CSV')
    args = parser.parse_args()
    out = args.out
    out.mkdir(parents=True, exist_ok=True)
    rows = compute()
    if args.direct is not None:
        verify_direct(args.direct, rows)
    alpha, integer = make_grid(rows)
    (out / 'distribution.json').write_text(json.dumps(rows,indent=2)+'\n')
    write_csv(out/'alpha.csv', ['x','largest_prime','alpha','h','E','period','fraction','minus_log_fraction_over_x'],alpha)
    write_csv(out/'integer-criterion.csv', ['x','largest_prime','k','j','h','E','period','inequality_holds'], integer)
    for x, r in rows.items():
        print(f"x={x} P={r['period']} phi={r['phi']} max_gap={r['longest_gap']} multiplicity={r['gaps'][r['longest_gap']]}")
    print('All exact normalization, finite-difference, direct-sieve, and cyclic-lift checks passed.')


if __name__ == '__main__':
    main()
