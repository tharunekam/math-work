"""Map every sequential-counter literal onto the rows of the 52 recorded CNFs.

Each threshold record is (DIMACS variable, level, zero-based column). Its truth
value is count(inputs[:level+column]) >= level. Signed inputs already account
for a complemented lower bound. Export a case with --case NAME --output PATH.
"""
import argparse
import gzip
import hashlib
import json
from itertools import combinations
from pathlib import Path

from critical_lower_sat import encode, shapes


def classify_counter(raw, fixed, required, lower, first_id):
    fixed_true = sum(fixed.get(v, False) for v in raw)
    free = [v for v in raw if v not in fixed]
    target = required - fixed_true
    size = len(free)
    rows = []
    cells = {}
    signed = [-v for v in free] if lower else free
    upper = size - target if lower else target
    if lower and target > size or not lower and target < 0:
        rows.append([])
        kind = 'impossible'
    elif lower and target <= 0 or not lower and size <= target:
        kind = 'redundant'
    elif lower and target == 1:
        kind = 'positive-clause'
        rows.append(free)
    elif lower and target == size:
        kind = 'positive-units'
        rows.extend([v] for v in free)
    else:
        if upper == size - 1:
            kind = 'negative-clause'
            rows.append([-v for v in signed])
        elif upper == 0:
            kind = 'negative-units'
            rows.extend([-v] for v in signed)
        else:
            kind = 'thresholds'

            def threshold(level, column):
                key = (level, column)
                if key not in cells:
                    cells[key] = first_id + len(cells)
                return cells[key]

            for col in range(size - upper):
                rows.append([-signed[col], threshold(1, col)])
                for level in range(1, upper + 1):
                    cell = threshold(level, col)
                    if col + upper + 1 < size:
                        rows.append([-cell, threshold(level, col + 1)])
                    if level < upper:
                        rows.append([-signed[col + level], -cell, threshold(level + 1, col)])
                    else:
                        rows.append([-signed[col + level], -cell])
    record = dict(kind=kind, raw=raw, required=required, lower=lower,
                  fixed_true=fixed_true, signed_inputs=signed, upper=upper,
                  thresholds=[[v,r,j] for (r,j),v in cells.items()], row_count=len(rows))
    return record, rows


def inspect_case(name, n, groups, maps, expected):
    edges = {pair: v for v, pair in enumerate(combinations(range(n), 2), start=1)}
    tags = [None] + [(c, j < mark) for c, (size, mark) in enumerate(groups) for j in range(size)]
    fixed = {}
    if groups:
        for (i, j), v in edges.items():
            if i == 0:
                fixed[v] = tags[j][1]
            elif tags[i][0] == tags[j][0]:
                fixed[v] = False
    jobs = [(list(edges.values()), 28, False)]
    if groups:
        d = sum(mark for _, mark in groups)
        for u in range(n):
            row = [edges[min(u,v),max(u,v)] for v in range(n) if u != v]
            jobs.append((row, d, True))
    original = encode(n, groups, maps)
    maximum = max(abs(v) for row in original for v in row)
    h = hashlib.sha256(f'p cnf {maximum} {len(original)}\n'.encode())
    for row in original:
        h.update((' '.join(map(str, row)) + ' 0\n').encode())
    if h.hexdigest() != expected:
        raise ValueError(f'{name}: original DIMACS hash mismatch')
    cursor = len(fixed)
    first_id = len(edges) + 1
    counters = []
    for raw, k, lower in jobs:
        record, rows = classify_counter(raw, fixed, k, lower, first_id)
        if original[cursor:cursor+len(rows)] != rows:
            raise ValueError(f'{name}: incorrect row layout starting at DIMACS clause {cursor+1}')
        record['first_clause'] = cursor + 1
        first_id += len(record['thresholds'])
        cursor += len(rows)
        counters.append(record)
    return dict(case=name, dimacs_sha256=expected, counters=counters)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--case', dest='selected')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if args.output and not args.selected:
        parser.error('--output requires one --case')
    base = Path(__file__).resolve().parent
    with gzip.open(base/'critical-lower-maps.json.gz', 'rt') as inp:
        maps = json.load(inp)
    with (base/'critical-lower-sat.json').open() as inp:
        cases = json.load(inp)['cases']
    if args.selected and args.selected not in cases:
        parser.error('unknown case')
    count = rows = thresholds = 0
    for name, n, groups in shapes():
        if args.selected and name != args.selected:
            continue
        result = inspect_case(name, n, groups, maps[name], cases[name]['cnf_sha256'])
        count += 1
        for counter in result['counters']:
            rows += counter['row_count']
            thresholds += len(counter['thresholds'])
        if args.output:
            args.output.write_text(json.dumps(result, separators=(',', ':')) + '\n')
    print(f'{count} CNFs matched; {rows} count clauses and {thresholds} threshold variables identified.')


if __name__ == '__main__':
    main()
