import argparse
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import zipfile

WORK = Path('/workspace/scratch/91ecf0fdc17d')
REPO = WORK / 'proofscope-82f0'
SCRATCH = WORK / 'upstream-audit-82f0/session-82f0/full-run-48927245556'
OUT = WORK / 'recovery/session-82f0/d1-receipt-scratch-retirement'
COMMIT = '2cbfb056f0495bd5fa96a9ebc5b83a6b7265510a'
PREFIX = 'verification/erdos128/session-82f0/shards/full/receipts/48927245556'
SESSION = 'sess-20261211-2255-82f0'


def fingerprint(path):
    size = path.stat().st_size
    sha = hashlib.sha256()
    blob = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    with path.open('rb') as stream:
        for data in iter(lambda: stream.read(1048576), b''):
            sha.update(data)
            blob.update(data)
    return {'bytes': size, 'sha256': sha.hexdigest(), 'git_blob': blob.hexdigest()}


def archive_binding(rel):
    path = REPO / rel
    assert path.is_file() and not path.is_symlink()
    binding = fingerprint(path)
    actual = subprocess.check_output(['git', '-C', str(REPO), 'rev-parse', COMMIT + ':' + rel], text=True).strip()
    assert actual == binding['git_blob']
    return {'path': rel, 'commit': COMMIT, **binding}


def save(path, value):
    encoded = json.dumps(value, indent=2).encode() + b'\n'
    assert not path.exists(), 'Do not overwrite retirement evidence'
    with path.open('xb') as stream:
        stream.write(gzip.compress(encoded, mtime=0))
        stream.flush()
        os.fsync(stream.fileno())
    return {'path': str(path), **fingerprint(path), 'decoded_sha256': hashlib.sha256(encoded).hexdigest()}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--execute', action='store_true')
    args = parser.parse_args()
    OUT.mkdir(parents=True, exist_ok=True)
    free_before = shutil.disk_usage(WORK).free
    archives, plan, preserved = [], [], []
    for path in sorted((SCRATCH / 'shards').glob('*/receipt.zip')):
        shard = path.parent.name
        assert re.fullmatch(r's\d\d', shard)
        assert path.resolve() == SCRATCH / 'shards' / shard / 'receipt.zip'
        assert not path.is_symlink()
        binding = archive_binding(f'{PREFIX}/{shard}/receipt.zip')
        archives.append(binding)
        actual = fingerprint(path)
        assert all(actual[k] == binding[k] for k in actual)
        plan.append({'kind': 'exact_duplicate_receipt_zip', 'path': str(path), **actual, 'archive': binding['path']})
    binding = archive_binding(f'{PREFIX}/final/receipt.zip')
    archives.append(binding)
    index = {}
    with zipfile.ZipFile(REPO / binding['path']) as package:
        for member in package.infolist():
            if member.is_dir():
                continue
            digest = hashlib.sha256()
            with package.open(member) as stream:
                for data in iter(lambda: stream.read(1048576), b''):
                    digest.update(data)
            index.setdefault((member.file_size, digest.hexdigest()), member.filename)
    raw = SCRATCH / 'final/raw'
    assert raw.is_dir() and not raw.is_symlink()
    for path in sorted(raw.rglob('*')):
        if path.is_symlink():
            preserved.append({'path': str(path), 'reason': 'symlink'})
            continue
        if not path.is_file():
            continue
        assert path.resolve().is_relative_to(raw.resolve())
        actual = fingerprint(path)
        member = index.get((actual['bytes'], actual['sha256']))
        if member is None:
            preserved.append({'path': str(path), **actual, 'reason': 'no exact archived member'})
        else:
            plan.append({'kind': 'exact_duplicate_final_raw_member', 'path': str(path), **actual, 'archive': binding['path'], 'zip_member': member})
    record = {'session_id': SESSION, 'created_at': datetime.now(timezone.utc).isoformat(), 'archive_commit': COMMIT,
              'authorization': 'Parent authorized only old D1 shard scratch receipt.zip duplicates and final/raw archived-member duplicates after Case255 launch.',
              'verified_archives': archives, 'planned': plan, 'preserved_unmatched': preserved,
              'preserved': ['all Git-backed archive/source files', 'all compact audit JSON', 'unique final objects.zip', 'all foreign paths'], 'git_mutation': False}
    plan_binding = save(OUT / 'verified-plan.json.gz', record)
    deleted, changed = [], []
    if args.execute:
        for item in plan:
            path = Path(item['path'])
            if not path.is_file() or path.is_symlink() or fingerprint(path) != {k: item[k] for k in ('bytes', 'sha256', 'git_blob')}:
                changed.append(item['path'])
                continue
            path.unlink()
            deleted.append(item)
    receipt = {'session_id': SESSION, 'finished_at': datetime.now(timezone.utc).isoformat(), 'executed': args.execute,
               'verified_plan': plan_binding, 'verified_archives': len(archives), 'planned_files': len(plan),
               'deleted_files': len(deleted), 'deleted_bytes': sum(x['bytes'] for x in deleted),
               'deleted_receipt_zips': sum(x['kind'] == 'exact_duplicate_receipt_zip' for x in deleted),
               'deleted_final_raw_files': sum(x['kind'] == 'exact_duplicate_final_raw_member' for x in deleted),
               'unmatched_preserved': len(preserved), 'changed_preserved': changed, 'free_before': free_before,
               'free_after': shutil.disk_usage(WORK).free, 'git_mutation': False,
               'deleted_paths': [x['path'] for x in deleted]}
    result = save(OUT / 'retirement-receipt.json.gz', receipt)
    print(json.dumps({**{k: v for k, v in receipt.items() if k != 'deleted_paths'}, 'receipt_binding': result}))


if __name__ == '__main__':
    main()
