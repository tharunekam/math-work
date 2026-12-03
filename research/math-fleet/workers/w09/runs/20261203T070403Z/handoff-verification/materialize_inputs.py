#!/usr/bin/env python3
"""Restore a transport-split canonical input, then verify all checker bytes.

The proof, statement and checker are committed normally. The canonical gzip is
stored in two binary parts solely because the connector caps a request at16MiB.
No decompression, recompression, input filtering or checker modification occurs.
"""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument('--root', type=Path, required=True)
parser.add_argument('--head', required=True)
args = parser.parse_args()
root = args.root.resolve()
here = Path(__file__).resolve().parent
manifest = json.loads((here / 'effective-inputs.json').read_text())
git = lambda *xs: subprocess.check_output(['git', *xs], cwd=root)
assert git('rev-parse', 'HEAD').decode().strip() == args.head

def sha256(b):
    return hashlib.sha256(b).hexdigest()

def blob(b):
    return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()

for path, record in manifest['materialized_inputs'].items():
    chunks = []
    for part in record['parts']:
        relative = (here / part['path']).relative_to(root).as_posix()
        b = git('show', args.head + ':' + relative)
        assert len(b) == part['bytes']
        assert sha256(b) == part['sha256'] and blob(b) == part['git_blob']
        chunks.append(b)
    b = b''.join(chunks)
    expected = manifest['files'][path]
    assert sha256(b) == expected['sha256'] and blob(b) == expected['git_blob']
    destination = root / path
    destination.parent.mkdir(parents=True, exist_ok=True)
    if destination.exists():
        assert destination.read_bytes() == b, 'Existing input differs; do not replace it'
    else:
        destination.write_bytes(b)
        destination.chmod(0o644)

for path, expected in manifest['files'].items():
    b = (root / path).read_bytes()
    assert len(b) == expected['bytes']
    assert sha256(b) == expected['sha256'] and blob(b) == expected['git_blob']
    if path not in manifest['materialized_inputs']:
        assert git('show', args.head + ':' + path) == b

for path in manifest['canonical_paths_confirmed_absent']:
    assert not (root / path).exists()
    assert not git('ls-tree', args.head, '--', path).strip()

print(json.dumps({'head_sha': args.head, 'all_effective_inputs_match': True,
                  'effective_file_count': len(manifest['files']),
                  'materialized_inputs': manifest['materialized_inputs']}, indent=2))
