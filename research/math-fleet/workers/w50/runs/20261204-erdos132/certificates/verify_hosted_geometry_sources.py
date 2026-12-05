"""Reconstruct the exact Lean sources and count the disjoint certified obstruction groups."""
import argparse
import hashlib
import json
from pathlib import Path
import re


def verify(records, source):
    groups, cells, pages, seen = set(), set(), set(), set()
    for record in records['records']:
        assert record['result'] == 'success'
        for filename, expected in record['modules'].items():
            if not re.fullmatch(r'Projection(?:Page|Shard)[0-9]+\.lean', filename) or filename in seen:
                raise ValueError(filename)
            seen.add(filename)
            content = (source / filename).read_bytes()
            if hashlib.sha256(content).hexdigest() != expected:
                raise ValueError('source hash mismatch for '+filename)
            if not filename.startswith('ProjectionPage'):
                continue
            pages.add(filename)
            text = content.decode()
            group = set(map(int,re.findall(r'^theorem good(\d+) : good g\d+ = true',text,re.M)))
            cell = set((int(g),int(c)) for g,c in re.findall(r'^theorem ok(\d+)_(\d+) :',text,re.M))
            if not group or groups & group or cells & cell or {g for g,c in cell} != group:
                raise ValueError('invalid or repeated group table '+filename)
            groups.update(group)
            cells.update(cell)
        print(f"shard {record['shard']} job {record['job_id']} matches its hosted SHA-256 values")
    print(f'{len(seen)} reconstructed Lean hashes, {len(pages)} pages, {len(groups)} distinct canonical groups, {len(cells)} checked obstruction cells')
    print('exit status 0')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('records',type=Path)
    p.add_argument('source',type=Path)
    a = p.parse_args()
    verify(json.loads(a.records.read_text()),a.source)
