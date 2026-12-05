"""Strict inventory validation for restored Lean object bundles."""
import hashlib
from pathlib import Path, PurePosixPath
import re


def verify_inventory(root, manifest='SHA256SUMS'):
    root = Path(root)
    ledger = root / manifest
    if not ledger.is_file() or ledger.is_symlink():
        raise ValueError('missing regular checksum ledger')
    expected = {}
    for line in ledger.read_text(encoding='utf-8').splitlines():
        m = re.fullmatch(r'([0-9a-f]{64}) [ *](.+)', line)
        if not m:
            raise ValueError('malformed checksum line')
        checksum, filename = m.groups()
        # GNU find emits ./name; compare the canonical name with the other ledger entries.
        filename = filename.removeprefix("./")
        p = PurePosixPath(filename)
        if (p.is_absolute() or not p.parts or '..' in p.parts or
                '\\' in filename or p.as_posix() != filename or filename == manifest or filename in expected):
            raise ValueError('unsafe or duplicate checksum name: ' + filename)
        expected[filename] = checksum
    if not expected:
        raise ValueError('empty checksum ledger')
    actual = set()
    for p in root.rglob('*'):
        if p.is_symlink() or not (p.is_dir() or p.is_file()):
            raise ValueError('unexpected nonregular object: ' + str(p))
        if p.is_file() and p != ledger:
            actual.add(p.relative_to(root).as_posix())
    if actual != set(expected):
        raise ValueError(f'checksum inventory mismatch: unlisted={sorted(actual-set(expected))}, missing={sorted(set(expected)-actual)}')
    for filename, checksum in expected.items():
        with (root / filename).open('rb') as f:
            if hashlib.file_digest(f, 'sha256').hexdigest() != checksum:
                raise ValueError('checksum mismatch: ' + filename)
    return len(actual)
