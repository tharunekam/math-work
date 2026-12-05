"""Check reconstructed Lean source bytes against the SHA-256 emitted in completed hosted jobs."""
import argparse
import hashlib
import json
from pathlib import Path
import re


def verify(records, source):
    roots, module_names = set(), set()
    pages = witnesses = 0
    for record in records['records']:
        assert record['result'] == 'success'
        count = 0
        for name, expected in record['modules'].items():
            if not re.fullmatch(r'Join(?:Page|Shard)[0-9]+\.lean', name):
                raise ValueError(name)
            if name in module_names:
                raise ValueError(f'duplicate module {name}')
            module_names.add(name)
            content = (source / name).read_bytes()
            if hashlib.sha256(content).hexdigest() != expected:
                raise ValueError(f'reconstructed SHA-256 mismatch: {name}')
            if not name.startswith('JoinPage'):
                continue
            pages += 1
            text = content.decode()
            local = set(map(int, re.findall(r'^namespace Erdos132\.Coverage\.JoinReplay\.R(\d+)$', text, re.M)))
            if not local or roots & local:
                raise ValueError(f'overlapping or empty page {name}')
            roots.update(local)
            count += len(local)
            word_lists = re.findall(r'^@\[expose\] def words : List Nat := \[([0-9, ]*)\]$', text, re.M)
            if len(word_lists) != len(local):
                raise ValueError(f'missing per-root witness lists {name}')
            witnesses += sum(len(re.findall(r'\d+', words)) for words in word_lists)
        print(f"shard {record['shard']} job {record['job_id']} verified {count} distinct root records")
    print(f'{len(module_names)} reconstructed Lean hashes matched across {pages} pages, {len(roots)} roots, {witnesses} compatible triple outcomes')
    print('exit status 0')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('records', type=Path)
    p.add_argument('source', type=Path)
    a = p.parse_args()
    verify(json.loads(a.records.read_text()), a.source)
