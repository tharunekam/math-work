"""Exact certificate for dyadic blocks through scale 119 using a cyclic Sidon ruler."""
from math import comb
import argparse
import json

from review_bands import certificate, required_count


FIRST = 72
LAST = 119
PRIME = 214_495_485_790_429


def ceil_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def verify_late_start_obstruction():
    # Beyond 81 the exponential comparison only becomes stronger.
    assert 2**82 > 25 * 84**12 and 85**12 < 2 * 84**12
    for j in range(75, 82):
        old_edges = sum(comb(required_count(i), 2) for i in range(j))
        assert required_count(j) > ceil_div(1 << j, 2 * old_edges) + 1


def certify():
    verify_late_start_obstruction()
    primes = {}
    certificate(PRIME, primes)
    sizes = [required_count(j) for j in range(LAST + 1)]
    forbidden = sum(comb(k, 2) for k in sizes[:FIRST])
    length = PRIME * (PRIME - 1)
    indices = range(FIRST, LAST + 1)
    short = [j for j in indices if 1 << j < length]
    full = [j for j in indices if 1 << j >= length]
    free = PRIME - 1
    rows = []
    for j in short + list(reversed(full)):
        assert free > 0
        alpha = max(free - forbidden, ceil_div(free**2, free + 2 * forbidden))
        width = min(1 << j, length)
        available = ceil_div(width * alpha, length)
        assert available >= sizes[j], (j, available, sizes[j])
        rows.append(dict(scale=j, free=free, independent=alpha, certified=available,
                         required=sizes[j], spare=available - sizes[j]))
        free -= sizes[j]
    return dict(first=FIRST, last=LAST, prime=PRIME, cyclic_order=length,
                generator=primes[PRIME]['witness'], old_differences=forbidden,
                first_full_window=full[0], total_points=sum(sizes),
                last_block=sizes[-1], remaining_ranks=free, rows=rows,
                prime_certificates=primes)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', action='store_true', help='emit all ranks, bounds, and Lucas certificates')
    args = parser.parse_args()
    result = certify()
    if args.json:
        print(json.dumps(result, sort_keys=True, indent=2))
    else:
        tight = min(result['rows'], key=lambda row: row['spare'])
        for name in ('first','last','prime','cyclic_order','generator','old_differences',
                     'first_full_window','total_points','last_block','remaining_ranks'):
            print(f'{name} = {result[name]}')
        print('minimum integer slack:', tight)
