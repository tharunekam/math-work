"""Recompute the exact prefix-only coverage of the registered A093811 H4 bound.

Build prefix_sweep.cpp with c++ -std=c++17 -O3. For the eight-place table run
python3 certify_prefixes.py ./prefix_sweep 8 6. The table is written to stdout.
All denominators are cleared with Fraction before the C++ integer scan.
"""
import argparse
from fractions import Fraction
from functools import cache
from math import isqrt, prod
from pathlib import Path
import subprocess


def decimal_product(n):
    return prod(map(int, str(n))) if n else 1


@cache
def cumulative_product_mass(n):
    """Sum P(0),...,P(n-1), counted directly rather than by the block formula."""
    return sum(decimal_product(j) for j in range(n))


def coefficient(y):
    lo = 10
    total = Fraction(0)
    for scale_digits in (1, 2, 3):
        hi = min(100, isqrt(10 ** scale_digits * y))
        if lo == hi:
            continue
        scale = 10 ** (scale_digits + 1)
        first = y * scale // hi
        last = ((y + 1) * scale + lo - 1) // lo
        mass = cumulative_product_mass(last + 1) - cumulative_product_mass(first)
        total += Fraction(mass, 45 ** 2 * 9 ** scale_digits)
        lo = hi
    assert lo == 100
    return total


def head(z, cutoff):
    """Independent evaluation by maximal intervals where floor(z/q) is constant."""
    total, q = 0, 1
    while q < cutoff:
        value = z // q
        last = min(cutoff - 1, z // value) if value else cutoff - 1
        total += (last + 1 - q) * decimal_product(value)
        q = last + 1
    return total


def integer_caps(width, upper_decade):
    rows = {}
    for y in range(10, 100):
        caps = {}
        for d in range(2, upper_decade + 1):
            factor = sum(Fraction(5, 9) ** j for j in range(d, 9))
            cap = 9 ** width * (Fraction(3757, 3000) - coefficient(y) * factor)
            caps[d] = cap.numerator // cap.denominator
        rows[y] = caps
    return rows


def check_summary(lines, caps, width, upper_decade):
    unit = 10 ** (width - 2)
    data = [list(map(int, line.split())) for line in lines.splitlines()]
    assert [row[0] for row in data] == list(range(10, 100))
    for row in data:
        y, unresolved, first, last, *counts_and_maxima = row
        assert len(counts_and_maxima) == 2 * (upper_decade - 1)
        assert sum(counts_and_maxima[::2]) + unresolved == unit
        if unresolved:
            assert y * unit <= first <= last < (y + 1) * unit
            for z in {first, last}:
                assert all(head(z, 10 ** d) > cap for d, cap in caps[y].items())
        else:
            assert first == last == -1
            for z in {y * unit, (y + 1) * unit - 1}:
                assert any(head(z, 10 ** d) <= cap for d, cap in caps[y].items())
        for d, maximum in enumerate(counts_and_maxima[1::2], 2):
            z = y * unit + unit // 2
            assert head(z, 10 ** d) <= maximum
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('executable', type=Path)
    parser.add_argument('width', type=int, choices=range(3, 10))
    parser.add_argument('upper_decade', type=int, choices=range(2, 7))
    args = parser.parse_args()
    caps = integer_caps(args.width, args.upper_decade)
    table = '\n'.join(' '.join(map(str, [y, *row.values()])) for y, row in caps.items()) + '\n'
    run = subprocess.run([str(args.executable.resolve()), str(args.width),
                          str(args.upper_decade), str(min(10**(args.width-2), 10**6))],
                         input=table, capture_output=True, text=True, check=True)
    check_summary(run.stdout, caps, args.width, args.upper_decade)
    print(run.stdout, end='')


if __name__ == '__main__':
    main()
