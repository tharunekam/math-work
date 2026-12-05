"""Check explicit completions of each local pencil against a common partial packing."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse
import hashlib
import json


def verify(table_path, ids_path, witnesses_path):
    table = [set(map(int, row.split())) for row in table_path.read_text().splitlines()]
    ids = {int(row) - 1 for row in ids_path.read_text().splitlines()}
    assert set(range(26)) <= ids
    partial = [table[i] for i in ids]
    assert all(len(b & c) <= 1 for b, c in combinations(partial, 2))
    proposed = {p: [] for p in range(1, 67)}
    for row in witnesses_path.read_text().splitlines():
        p, *b = map(int, row.split())
        b = set(b)
        assert len(b) == 6 and p in b and b <= set(range(1, 67)) and len(b & set(range(1, 14))) <= 1
        proposed[p].append(b)
    exterior_quota = Counter(p for b in table[:26] for p in b if p >= 14)
    consensus = Counter()
    for p, extra in proposed.items():
        at_p = [b for b in partial if p in b] + extra
        assert len(at_p) == 13
        assert (set.union(*at_p) - {p}) == set(range(1, 67)) - {p}
        assert all(len(b & c) <= 1 for b, c in combinations(partial + extra, 2))
        exterior = [b for b in partial + extra if min(b) >= 14]
        degrees = Counter(p for b in exterior for p in b)
        assert all(0 <= 2 * n - degrees[x] <= 26 - len(exterior) for x, n in exterior_quota.items())
        for b in at_p:
            consensus[tuple(sorted(b))] += 1
    registered = {}
    for p in range(1, 67):
        lines = [b for b in partial if p in b] + proposed[p]
        for b in lines:
            for q in b - {p}:
                registered[p, q] = b
    matching = sum(registered[p,q] == registered[q,p] for p, q in combinations(range(1, 67), 2))
    return {'partial_blocks': len(partial), 'partial_pairs_covered': 15 * len(partial),
            'completed_pencils': len(proposed), 'line_count_per_local_pencil':13,
            'agreements_among_the_2145_point_pairs': matching,
            'lines_by_number_of_local_pencils_containing_them': dict(sorted(Counter(consensus.values()).items())),
            'witness_sha256': hashlib.sha256(witnesses_path.read_bytes()).hexdigest()}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('table', type=Path)
    parser.add_argument('ids', type=Path)
    parser.add_argument('witnesses', type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.table, args.ids, args.witnesses), indent=2))
