"""Append one independently verified W141 proof to a publisher manifest snapshot."""
import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile

from read_official import validate


def append_manifest(before, row):
    manifest = json.loads(before)
    encode = lambda m: (json.dumps(m, indent=2, ensure_ascii=False)+'\n').encode()
    if encode(manifest) != before:
        raise ValueError('unrecognized publisher manifest formatting')
    occupied = [r for r in manifest['files'] if r['path'] == row['path']]
    if occupied:
        if occupied != [row]:
            raise ValueError('the exact target already has a different publisher entry')
        return before
    manifest['files'].append(row)
    return encode(manifest)


def prepare(worker, manifest_path, archive, action_commit, archive_sha, source_commit, dest):
    clean = json.loads((worker/'publication/clean-commit.json').read_text())
    if not re.fullmatch('[0-9a-f]{40}', source_commit):
        raise ValueError('source checkpoint is not an immutable Git commit')
    proof_path = clean['proof_path']
    source = worker/'subgraph'/proof_path
    contents = source.read_bytes()
    if sha256(archive.read_bytes()).hexdigest() != archive_sha:
        raise ValueError('archive differs from its GitHub Actions SHA-256')
    with ZipFile(archive) as z:
        if z.testzip() or z.read('submission-tree.txt').decode().strip() != clean['tree']:
            raise ValueError('incorrect clean tree or corrupt archive')
        head = z.read('fork-head.txt').decode().strip()
        if head == clean['head']:
            if z.read('submission-pack-sha256.txt').decode().strip() != clean['pack_sha256']:
                raise ValueError('incorrect clean pack')
        else:
            live = json.loads((worker/'publication/visible-fork.json').read_bytes())
            if head != live['head'] or any(live[k] != clean[k] for k in
                    ('base', 'tree', 'proof_path', 'proof_blob', 'proof_sha256', 'changes')):
                raise ValueError('archive does not refer to the checked live fork branch')
        raw_verdict = z.read('verdict.json')
    report = validate(archive, source, action_commit, clean_base=clean['base'], clean_fork=head)
    folder = 'verification/oma-publication'
    blob = sha1(b'blob '+str(len(contents)).encode()+b'\0'+contents).hexdigest()
    if blob != clean['proof_blob'] or report['proof_sha256'] != clean['proof_sha256']:
        raise ValueError('the verified proof bytes changed')
    row = {'blob':blob, 'checked_against':clean['base'], 'kind':'new exact proof',
           'path':proof_path, 'receipt':folder+'/receipts/'+Path(proof_path).stem+'.json',
           'receipt_sha256':sha256(raw_verdict).hexdigest(), 'sha256':report['proof_sha256'],
           'source':folder+'/'+proof_path, 'source_branch':'research/math-fleet/w141',
           'source_commit':source_commit, 'source_path':clean['worker_source_path']}
    manifest = append_manifest(manifest_path.read_bytes(), row)
    dest.mkdir(parents=True, exist_ok=True)
    (dest/'ready.json').write_bytes(manifest)
    (dest/'verdict.json').write_bytes(raw_verdict)
    (dest/'entry.json').write_text(json.dumps(row,indent=2)+'\n')
    return row


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for field in ('worker','manifest','archive'):
        p.add_argument(field, type=Path)
    for field in ('action_commit','archive_sha','source_commit'):
        p.add_argument(field)
    p.add_argument('dest', type=Path)
    a = p.parse_args()
    print(json.dumps(prepare(a.worker,a.manifest,a.archive,a.action_commit,
                             a.archive_sha,a.source_commit,a.dest),indent=2))
