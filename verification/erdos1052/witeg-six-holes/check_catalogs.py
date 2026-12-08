"""Audit every finite j=0 H3 terminal rectangle using exact integer arithmetic."""
import argparse
import gzip
import hashlib
import json
from collections import Counter
from pathlib import Path

from make_terminallist_proof import grid


def main():
    args = argparse.ArgumentParser()
    args.add_argument('archive', type=Path)
    args.add_argument('output', type=Path)
    args.add_argument('--factor-dir', type=Path)
    options = args.parse_args()
    rows = []
    totals = Counter()
    all_witnesses = hashlib.sha256()
    raw_archive = hashlib.sha256()
    for line in gzip.open(options.archive, 'rb'):
        raw_archive.update(line)
        row = json.loads(line)
        w = row['w']
        cache = options.factor_dir / f'factors{w}.json' if options.factor_dir else None
        extra = json.loads(cache.read_bytes()) if cache and cache.is_file() else {}
        k_max, i_max, witnesses = grid(row, extra)
        counts = Counter()
        row_hash = hashlib.sha256()
        catalog = set(row['terminals'])
        represented = set()
        for k, i, (code, evidence) in witnesses:
            p = 2**k * w**i - 1
            if code == 0:
                assert p in catalog
                represented.add(p)
            elif code == 1:
                assert p < 2100 or p == w
            elif code == 2:
                assert 1 < evidence < p and p % evidence == 0
            elif code == 3:
                assert evidence in (2, 3, 5, 7, 11)
                assert 1 < evidence < p and pow(evidence, p-1, p) != 1
            else:
                raise ValueError(code)
            counts[('listed', 'outside', 'divisor', 'fermat')[code]] += 1
            payload = f'{w},{k},{i},{p},{code},{evidence}\n'.encode('ascii')
            row_hash.update(payload)
            all_witnesses.update(payload)
        assert represented == catalog
        assert sum(counts.values()) == k_max*(i_max+1)
        rows.append(dict(w=w, k_max=k_max, i_max=i_max, counts=dict(counts),
                         witness_sha256=row_hash.hexdigest()))
        totals.update(counts)
    assert len(rows) == len({row['w'] for row in rows}) == 922
    report = dict(scope='Independent integer validation of terminal-catalog coverage in the finite j=0 rectangles. Each unlisted in-range candidate has a proper divisor or a Fermat counterexample below the candidate. The other terminal strips and the tree traversal are separate obligations. Stock-kernel results require individual Lean runs.',
                  raw_archive_sha256=raw_archive.hexdigest(), witness_sha256=all_witnesses.hexdigest(),
                  total_cells=sum(totals.values()), counts=dict(totals), rows=rows)
    options.output.write_text(json.dumps(report, separators=(',', ':'))+'\n')
    print(len(rows), report['total_cells'], dict(totals), report['witness_sha256'])


if __name__ == '__main__':
    main()
