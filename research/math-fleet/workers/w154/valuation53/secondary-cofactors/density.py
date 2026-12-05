"""Exact density of second exponents admitted by the certified divisibility tests."""

from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import json


# These dyadic levels were eliminated in Unitary53SecondExponent.secondary_levels.
EARLIER_LEVELS = (1, 2, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16)


def allowed_at_level(divisors):
    """Factor the count into coprime blocks and apply exact inclusion-exclusion."""
    blocks = []
    for divisor in divisors:
        overlapping = [block for block in blocks if any(gcd(divisor, n) > 1 for n in block)]
        blocks = [block for block in blocks if block not in overlapping]
        blocks.append([divisor] + [n for block in overlapping for n in block])
    allowed = Fraction(1)
    for block in blocks:
        mass = Fraction(1)
        for size in range(1, len(block) + 1):
            mass += sum(Fraction((-1) ** size, lcm(*subset)) for subset in combinations(block, size))
        allowed *= mass
    return allowed


def count_exponents(receipt):
    levels = {int(k): row for k, row in receipt['levels'].items()}
    if set(EARLIER_LEVELS).intersection(levels):
        raise ValueError('The earlier and new exponents overlap')
    last = max(levels)
    # For u=f/128 the class v2(f)=k has density 2^-(k-6).
    # The class v2(f)>last consists of all u divisible by 2^(last-6).
    total = Fraction(1, 2 ** (last - 6))
    odd_period = 1
    for level in range(7, last + 1):
        if level in EARLIER_LEVELS:
            continue
        row = levels.get(level, {'forbidden_divisors': [], 'surviving_fraction_of_odd_t': '1'})
        divisors = row['forbidden_divisors']
        surviving = allowed_at_level(divisors)
        if surviving != Fraction(row['surviving_fraction_of_odd_t']):
            raise ValueError(f'Density disagreement at level {level}')
        total += surviving / 2 ** (level - 6)
        odd_period = lcm(odd_period, *divisors)
    period = odd_period * 2 ** (last - 6)
    survivors = period * total
    assert survivors.denominator == 1
    return {
        'normalized_variable': 'u=f/128',
        'last_tested_level': last,
        'period': period,
        'survivors_in_period': int(survivors),
        'surviving_fraction': str(total),
        'raw_exponent_fraction': str(total / 128),
    }


if __name__ == '__main__':
    base = Path(__file__).resolve().parent
    print(json.dumps(count_exponents(json.loads((base / 'receipt.json').read_text())), indent=2))
