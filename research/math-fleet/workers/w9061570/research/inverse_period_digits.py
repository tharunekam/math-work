"""Exact period search using decimal carry updates and balanced divisor lists."""
from argparse import ArgumentParser
from hashlib import sha256
from math import prod
from pathlib import Path
import json

from sympy import factorint
from inverse_period_published import parses


def half_divisors(factors):
    values = [1]
    for prime, exponent in factors:
        powers = [prime**index for index in range(exponent + 1)]
        values = [value * power for value in values for power in powers]
    return values


def split_divisors(factors):
    groups = [[], []]
    sizes = [1, 1]
    for prime, exponent in sorted(factors.items(), key=lambda item: (-item[1], item[0])):
        side = int(sizes[1] < sizes[0])
        groups[side].append((prime, exponent))
        sizes[side] *= exponent + 1
    return half_divisors(groups[0]), half_divisors(groups[1])


def search(period, factorizations, checkpoint=None):
    factors = {int(p): int(e) for p, e in factorizations[str(period)].items()}
    assert prod(prime**exponent for prime, exponent in factors.items()) == 10**period - 1
    lower_periods = [10**(period // prime) - 1 for prime in factorint(period)]
    left, right = split_divisors(factors)
    counts = [0, 0]
    matches = []
    start = 0
    source_hash = sha256(Path(__file__).read_bytes()).hexdigest()
    if checkpoint is not None and checkpoint.exists():
        previous = json.loads(checkpoint.read_text())
        if (previous.get('period') == period and
                previous.get('source_sha256') == source_hash and
                previous.get('factorization') == {str(p): e for p, e in factors.items()}):
            start = previous['completed_outer_divisors']
            counts = previous['counts']
            matches = previous['encodings']

    def save(completed):
        if checkpoint is None:
            return
        record = dict(period=period, completed_outer_divisors=completed,
                      total_outer_divisors=len(left), counts=counts, encodings=matches,
                      source_sha256=source_hash, factorization=factors)
        temporary = checkpoint.with_suffix('.partial')
        temporary.write_text(json.dumps(record, separators=(',', ':')) + '\n')
        temporary.replace(checkpoint)

    unit_inverses = {1: 1, 3: 7, 7: 3, 9: 9}
    for outer in range(start, len(left)):
        for other in right:
            denominator = left[outer] * other
            if denominator < 100 or any(value % denominator == 0 for value in lower_periods):
                continue
            counts[0] += 1
            cofactor = denominator + 10
            inverse_unit = unit_inverses[denominator % 10]
            encoding = (inverse_unit * denominator - 1) // 10
            for length in range(1, period + 1):
                carry = (-encoding * inverse_unit) % 10
                encoding = (encoding + carry * denominator) // 10
                # The valid width interval is denominator/100 ≤ encoding < denominator/10.
                # A nonzero carry places the new residue outside that interval.
                if carry or denominator > 100 * encoding:
                    continue
                counts[1] += 1
                decomposition = parses(cofactor, encoding)
                if decomposition is None:
                    continue
                assert cofactor == prod(p**e for p, e in decomposition)
                assert str(encoding) == ''.join(str(value) for pair in decomposition for value in pair)
                assert (10 * encoding * 10**length + 1) % denominator == 0
                matches.append([cofactor, encoding, length, period, decomposition])
        if (outer + 1) % 32 == 0:
            save(outer + 1)
        if (outer + 1) % 256 == 0:
            print('period', period, 'outer', outer + 1, '/', len(left),
                  'denominators', counts[0], 'widths', counts[1], flush=True)
    save(len(left))
    return dict(period=period, factorization=factors,
                exact_denominators=counts[0], width_candidates=counts[1], encodings=matches)


def main():
    parser = ArgumentParser()
    parser.add_argument('start', type=int)
    parser.add_argument('stop', type=int)
    parser.add_argument('output')
    parser.add_argument('--verify', action='append', default=[])
    args = parser.parse_args()
    factor_data = json.loads(Path('published-repunit-factorizations.json').read_text())['factorizations']
    expected = {}
    for source in args.verify:
        expected.update({row['period']: row for row in
                         map(json.loads, Path(source).read_text().splitlines())})
    output = Path(args.output)
    done = {}
    if output.exists():
        done = {row['period']: row for row in map(json.loads, output.read_text().splitlines())}
    with output.open('a', buffering=1) as stream:
        for period in range(args.start, args.stop + 1):
            if period in done:
                continue
            record = search(period, factor_data, output.with_suffix('.state.json'))
            if period in expected:
                for key in ['exact_denominators', 'width_candidates', 'encodings']:
                    assert record[key] == expected[period][key], (period, key, record, expected[period])
            print(json.dumps(record, separators=(',', ':')), file=stream)
            print('complete', period, record['exact_denominators'],
                  record['width_candidates'], len(record['encodings']), flush=True)


if __name__ == '__main__':
    main()
