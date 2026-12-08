"""Verify a product-transposition receipt using only exact standard-library arithmetic."""
import argparse
import hashlib
import json
import math
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def is_square(value):
    value = Fraction(value)
    return (value >= 0 and math.isqrt(value.numerator) ** 2 == value.numerator
            and math.isqrt(value.denominator) ** 2 == value.denominator)


def read(path):
    return json.loads(path.read_text())


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_rectangle(rows, columns, hits, target):
    fixed = sorted(rows)
    assert len(fixed) == len(set(fixed)) == 5
    assert len(hits) == len(set(hits)) == 4
    assert all(is_square(y + columns[i]) for i in hits for y in fixed)
    target_columns, target_rows = target
    scale = Fraction(target_columns[-1] - target_columns[0], fixed[-1] - fixed[0])
    shift = target_columns[0] - scale * fixed[0]
    assert is_square(scale) and [scale * y + shift for y in fixed] == target_columns
    assert {scale * columns[i] - shift for i in hits} == target_rows


def main():
    here = Path(__file__).resolve().parent
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--receipt', type=Path, required=True)
    cli.add_argument('--original-products', type=Path)
    args = cli.parse_args()
    receipt = read(args.receipt)
    signed_path = here / 'transpose-final.json'
    assert receipt['signed_grids_sha256'] == sha256(signed_path)
    assert receipt['original_products_sha256'] == (
        sha256(args.original_products) if args.original_products else None)
    signed = read(signed_path)
    grids, sources = {}, {}
    for table, (a, b, _) in enumerate(read(here / 'seeds.json'), 1):
        rows = {Fraction(z * z - b[0] ** 2) for z in a}
        sources['table', table] = ([Fraction(z * z) for z in b], rows)
        for omitted in range(len(b)):
            retained = [v for j, v in enumerate(b) if j != omitted]
            denom = math.gcd(*retained) ** 2
            grids[len(grids)] = ([Fraction(z * z, denom) for z in retained],
                                 {y / denom for y in rows})
    first = len(grids)
    for entry in signed['grids']:
        key = entry['id']
        grid = ([Fraction(z * z) for z in entry['compact_roots']],
                {Fraction(*y) for y in entry['known_rows']})
        if key in grids:
            assert grids[key] == grid
        grids[key] = grid
    fresh_start = len(grids)
    for entry in receipt['additional_grids']:
        assert entry['id'] == len(grids)
        grids[len(grids)] = ([Fraction(z * z) for z in entry['roots']],
                             {Fraction(*y) for y in entry['known']})
    shape_widths = defaultdict(list)
    for grid, (values, offsets) in sorted(grids.items()):
        assert len(values) == len(set(values)) == 5 and sorted(values) == values
        assert len(offsets) == 4 and all(is_square(c + y) for c in values for y in offsets)
        width = values[-1] - values[0]
        normalized = tuple((c - values[0]) / width for c in values)
        assert all(not is_square(width / prev) for prev in shape_widths[normalized])
        shape_widths[normalized].append(width)
        sources['grid', grid] = (values, offsets)

    pools = defaultdict(set)
    single = 0

    def inspect_single(source, n, d, hits, target=None):
        nonlocal single
        cols, rows = sources[source]
        y = Fraction(n, d)
        assert y not in rows and [j for j, c in enumerate(cols) if is_square(c + y)] == hits
        assert len(hits) == 4
        pools[source, tuple(hits)].add(y)
        if target is not None:
            check_rectangle(rows | {y}, cols, hits, grids[target])
            single += 1

    for i, n, d, hits in read(here / 'split-result.json')['additional_four_or_more']:
        inspect_single(('table', i), n, d, hits)
    for stage in signed['stages']:
        for i, n, d, hits in stage['four_or_more']:
            inspect_single(('grid', i), n, d, hits)
    if args.original_products:
        for record, target in zip(read(args.original_products)['four_column_rows'],
                                  receipt['original_product_links'], strict=True):
            i, n, d, hits = record
            inspect_single(('table', i), n, d, hits, target)
    else:
        assert not receipt['original_product_links']
    for i, n, d, hits, target in receipt['generated_links']:
        inspect_single(('grid', i), n, d, hits, target)
    for search in receipt['additional_signed_searches']:
        for i, n, d, hits, target in search['generated_links']:
            inspect_single(('grid', i), n, d, hits, target)

    expected = set()
    for (source, hits), extras in pools.items():
        known = sources[source][1]
        for rows in combinations(sorted(known | extras), 5):
            if len(set(rows) & extras) >= 2:
                expected.add((source, hits, rows))
    observed = set()
    for source_dict, hits, rows_data, target in receipt['cloud_links']:
        source, = source_dict.items()
        rows = tuple(sorted(Fraction(*y) for y in rows_data))
        check_rectangle(rows, sources[source][0], hits, grids[target])
        record = (source, tuple(hits), rows)
        assert record not in observed
        observed.add(record)
    assert expected == observed
    assert [r['grid'] for r in receipt['table_records']] == list(range(first, len(grids)))
    assert [r['grid'] for r in receipt['additional_signed_searches']] == list(range(fresh_start, len(grids)))
    assert all(r['known_recovered'] == 4 for r in receipt['table_records'])
    assert not receipt['witnesses']
    print(f'{len(grids)} distinct affine-square shapes; {len(grids)-first} product-scanned grids; '
          f'{single} verified individual transpositions; all {len(observed)} pooled transpositions verified.')


if __name__ == '__main__':
    main()
