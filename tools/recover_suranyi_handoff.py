#!/usr/bin/env python3
"""Read-only recovery of the existing Suranyi proof packet from its original checkout.

Run in the originating research environment. Never claims, commits, pushes,
recompiles, or performs network requests. The resulting private archive is for
handoff to the original coordinator or authorized continuation session, not
an automatic public submission. Python standard library and Git only.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path('/tmp/math-fresh-8d35-yhb1brft')
COORD = Path('/tmp/claim-8d35')
COMMIT = 'f555b9fef6b3149c18a547af40fcb446bf20dc3f'
PREFIX = 'research/suranyi-matrix-trace-inequality'
EXPECTED_COUNT = 19
EXPECTED_BYTES = 33303
KNOWN_HASHES = {
    'SuranyiCounterexample.lean': '6fec6bc4b0b9520e7c3623e3dc6d5c4f356a165c88ff4bdaabdbb48206e2c185',
    'certificate.json': '8c4b21b8947978f3042e0a32c78a79e3a805f89ed9c429161fc5db296f1aafb1',
    'Audit.lean': '8902972b953ee3b00871ce6bef47be1c8f753e431a5552e2b4b40a5f1421d457',
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(repo, *args):
    return subprocess.run(['git', '-C', str(repo), *args], check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout


def extract_tree(repo, commit, prefix, count, size):
    resolved = git(repo, 'rev-parse', '--verify', commit + '^{commit}').decode().strip()
    if resolved != commit:
        raise ValueError('Commit identity mismatch')
    raw = git(repo, 'ls-tree', '-r', '-z', commit, '--', prefix + '/')
    out = {}
    for entry in raw.split(b'\0'):
        if not entry:
            continue
        meta, name = entry.split(b'\t', 1)
        mode, kind, oid = meta.decode('ascii').split()
        name = name.decode('utf-8', errors='strict')
        if (not name.startswith(prefix + '/') or '..' in PurePosixPath(name).parts
                or kind != 'blob' or mode not in ('100644', '100755')):
            raise ValueError('Unexpected or unsafe Git tree entry: ' + name)
        if name in out:
            raise ValueError('Duplicate tree entry: ' + name)
        data = git(repo, 'cat-file', 'blob', oid)
        if len(oid) != 40:
            raise ValueError('Unexpected object ID format')
        object_sha = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
        if object_sha != oid:
            raise ValueError('Blob identity mismatch: ' + name)
        out[name] = (data, oid, mode)
    if len(out) != count or sum(len(v[0]) for v in out.values()) != size:
        raise ValueError('Frozen snapshot differs from expected %d files, %d bytes' % (count, size))
    return out


def validate_known(tree):
    checks = {}
    for basename, digest in KNOWN_HASHES.items():
        matching = [path for path, (data, _, _) in tree.items()
                    if PurePosixPath(path).name == basename and sha(data) == digest]
        if not matching:
            raise ValueError('No frozen file matches recorded SHA-256 for ' + basename)
        checks[basename] = matching
    return checks


def add_context(members, metadata, name, path, expected=None):
    """Collect only named handoff files, never entire workspaces or credentials."""
    if not path.is_file() or path.is_symlink():
        metadata[name] = {'status': 'missing_or_not_regular'}
        return
    data = path.read_bytes()
    digest = sha(data)
    if expected is not None and digest != expected:
        metadata[name] = {'status': 'hash_mismatch_not_included', 'sha256': digest,
                          'expected_sha256': expected}
        return
    if len(data) > 4 * 1024 * 1024:
        metadata[name] = {'status': 'too_large_not_included', 'bytes': len(data)}
        return
    members['private_handoff/' + name] = data
    metadata[name] = {'status': 'included', 'sha256': digest, 'bytes': len(data),
                      'matches_recorded_hash': True if expected is not None else None}


def write_zip(path, members):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        raise FileExistsError('Refusing to overwrite existing archive: ' + str(path))
    fd, temp = tempfile.mkstemp(prefix='.suranyi-recovery-', dir=path.parent)
    os.close(fd)
    try:
        with zipfile.ZipFile(temp, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            for name, data in sorted(members.items()):
                info = zipfile.ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100600 << 16
                z.writestr(info, data)
        with zipfile.ZipFile(temp, 'r') as z:
            if z.testzip() is not None or set(z.namelist()) != set(members):
                raise ValueError('Archive integrity check failed')
            for name, data in members.items():
                if z.read(name) != data:
                    raise ValueError('Archive readback mismatch: ' + name)
        # Exclusive link avoids a race with another writer at the destination.
        os.link(temp, path)
    finally:
        os.unlink(temp)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root', type=Path, default=ROOT)
    p.add_argument('--coordinator', type=Path, default=COORD)
    p.add_argument('--output', type=Path, default=Path('suranyi_verified_handoff.zip'))
    args = p.parse_args()
    repo = args.root / 'site'
    if not repo.is_dir():
        raise FileNotFoundError('Original checkout unavailable: ' + str(repo))
    tree = extract_tree(repo, COMMIT, PREFIX, EXPECTED_COUNT, EXPECTED_BYTES)
    checks = validate_known(tree)
    members = {'frozen_public/' + name: data for name, (data, _, _) in tree.items()}
    ctx = {}
    add_context(members, ctx, 'SESSION.json', args.root / 'SESSION.json')
    add_context(members, ctx, 'suranyi-public-freeze.json', args.root / 'suranyi-public-freeze.json')
    add_context(members, ctx, 'suranyi-reference-verdict.json', args.root / 'suranyi-reference-verdict.json')
    base = args.coordinator / 'suranyi'
    add_context(members, ctx, 'file-ledger.json', base / 'final-package/file-ledger.json',
                '191da91050f8146d92eb28a5bb66383d57f900910574c70cedede55b46a510f1')
    add_context(members, ctx, 'tree-elements.json', base / 'final-package/tree-elements.json',
                'ebf05953207d3fe7876519a6d39804479b5136f1e0b037a0c7e31fcb3976a6ad')
    add_context(members, ctx, 'fork-pr-body-reference.md', base / 'fork-pr-body-reference.md',
                '084ac38ef0bb23b643712a32ccf059a8b5f0f05decb6aee89f5de7cec44f8d57')
    add_context(members, ctx, 'maintainer-routing-inquiry-draft.md', base / 'maintainer-routing-inquiry-draft.md')
    add_context(members, ctx, 'routing-notes.md', base / 'routing-notes.md')
    add_context(members, ctx, 'cash-claim-receipt.json', args.coordinator / 'cash-claim-receipt.json')
    # Collect bounded, explicitly named retry receipts; they may be stale.
    receipts = sorted(args.coordinator.glob('suranyi-retry-*.json'))[-20:]
    for receipt in receipts:
        if re.fullmatch(r'suranyi-retry-[A-Za-z0-9_-]+\.json', receipt.name):
            add_context(members, ctx, receipt.name, receipt)
    manifest = {
        'frozen_commit': COMMIT, 'tree_prefix': PREFIX,
        'frozen_file_count': len(tree), 'frozen_bytes': sum(len(v[0]) for v in tree.values()),
        'known_source_hash_matches': checks,
        'frozen_files': {name: {'sha256': sha(data), 'git_blob': oid, 'mode': mode,
                                'bytes': len(data)} for name, (data, oid, mode) in sorted(tree.items())},
        'private_handoff': ctx,
        'scope': 'Archive readback and recorded byte/hash checks only. Not a new Lean run, live ownership, CI, submission, merge, or prize receipt.',
    }
    members['RECOVERY_MANIFEST.json'] = (json.dumps(manifest, indent=2, sort_keys=True) + '\n').encode()
    members['HANDOFF_README.txt'] = (
        'PRIVATE HANDOFF ONLY. The frozen_public subtree is extracted from the recorded immutable Git commit, not the working tree.\n'
        'Private context files may contain internal coordination data; inspect before sharing. Never publish them with the proof.\n'
        'Check current root/agent status, current protocol, ownership and backoff before any shared writes. Only the authorized coordinator may publish.\n'
        'The original frozen proof was checked locally, but this export is not an official CI run or canonical acceptance.\n'
        'Missing or changed receipts are recorded in RECOVERY_MANIFEST.json; do not silently assume they passed.\n'
        'The root checkout contains both math lanes; do not push its mixed checkpoint branch.\n'
        'Suranyi is already disproved; do not submit a stale open-problem proposal. Seek transparent maintainer curation through permitted channels.\n'
        'Shallit remains open; do not change its owners or duplicate its work.\n'
    ).encode()
    write_zip(args.output, members)
    print(json.dumps({'archive': str(args.output.resolve()), 'sha256': sha(args.output.read_bytes()),
                      'frozen_files': len(tree), 'frozen_bytes': EXPECTED_BYTES,
                      'handoff_context': ctx}, indent=2))


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as e:
        print('RECOVERY BLOCKED: ' + str(e), file=sys.stderr)
        sys.exit(1)
