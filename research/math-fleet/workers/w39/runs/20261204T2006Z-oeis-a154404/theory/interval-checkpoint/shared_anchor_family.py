"""Recreate the full common difference progression of the two earlier a(n)=3 examples."""
import argparse
import array
import json
import math
from pathlib import Path

from first_joint_wheel import terms


def run(prefix):
    lower, upper = 2**61, 2**62
    anchors = [166783506456973, 923076444540835]
    difference = anchors[1] - anchors[0]
    factors = [2, 3, 17, 19, 29, 31, 53, 937, 8741]
    assert math.prod(factors) == difference
    for p in factors:
        assert all(p % d for d in range(2, math.isqrt(p)+1))
    first = lower + (anchors[0] - lower) % difference
    members = range(first, upper, difference)
    fib, cats = terms(upper)
    shifts = sorted({f+c for f in fib for c in cats if f+c <= upper-3 and math.gcd(first-f-c, difference) == 1})
    with prefix.with_suffix('.bin').open('wb') as out:
        array.array('Q', members).tofile(out)
    prefix.with_suffix('.shifts').write_text('\n'.join(map(str, shifts))+'\n')
    row = {'lower': lower, 'upper': upper, 'anchors': anchors, 'difference': difference,
           'modulus_factorization': {p: 1 for p in factors}, 'first_n': first,
           'targets': len(members), 'surviving_shifts': len(shifts)}
    prefix.with_suffix('.json').write_text(json.dumps(row, indent=2)+'\n')


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('prefix', type=Path)
    run(ap.parse_args().prefix)
