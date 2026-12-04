#!/usr/bin/env python3
"""Preserve the checked compact proof as ordinary bounded Git blobs.

No solver, checker, network operation or remote write is performed here.
The archive is split losslessly; exact byte hashes are verified on readback.
"""
from pathlib import Path
import gzip
import hashlib
import json
import shutil

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'main-c3333-certificate'
CHUNK = 4 * 1024 * 1024


def sha(data):
    return hashlib.sha256(data).hexdigest()


def meta(path):
    b = path.read_bytes()
    return {'path': path.name, 'bytes': len(b), 'sha256': sha(b),
            'git_blob': hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}


def main():
    if OUT.exists():
        raise SystemExit('Refusing to overwrite frozen main certificate packet')
    OUT.mkdir()
    compressed = (ROOT / 'c3333-verifier/verification/addition-only.drat.gz').read_bytes()
    assert len(compressed) == 20314001
    assert sha(compressed) == '5bcc77d38086c24532fde9edb1f8d9ae71746d87051ec0373dcf8a7ee57ef957'
    proof = gzip.decompress(compressed)
    assert len(proof) == 64367174
    assert sha(proof) == '5ea3a4cc31f834b9f7b0d08085c5423f951d781f4505062802b30da10172badf'
    parts = []
    for i, offset in enumerate(range(0, len(compressed), CHUNK)):
        path = OUT / f'proof-gzip.part-{i:03d}'
        path.write_bytes(compressed[offset:offset+CHUNK])
        parts.append(meta(path))
    assert b''.join((OUT / p['path']).read_bytes() for p in parts) == compressed
    cnf = (ROOT / 'c3333-replay/complete-c3333.cnf').read_bytes()
    assert sha(cnf) == '83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a'
    path = OUT / 'complete-c3333.cnf.gz'
    with path.open('wb') as f:
        with gzip.GzipFile(fileobj=f, filename='', mode='wb', mtime=0, compresslevel=9) as g:
            g.write(cnf)
    assert gzip.decompress(path.read_bytes()) == cnf
    checker = ROOT / 'c3333-verifier/drat-trim/drat-trim.c'
    assert sha(checker.read_bytes()) == 'd834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee'
    shutil.copyfile(checker, OUT / 'drat-trim.c')
    shutil.copyfile(ROOT / 'c3333-verifier/verification/addition-only-check/result.json', OUT / 'external-check-receipt.json')
    manifest = {
        'schema_version': 1, 'scope': 'Externally verified strengthened C3333 finite formula only',
        'official_checked': False, 'kernel_checked': False, 'full_root_solved': False,
        'maximum_part_bytes': CHUNK, 'proof_parts_in_order': parts,
        'proof_gzip': {'bytes': len(compressed), 'sha256': sha(compressed)},
        'proof': {'restored_path': 'addition-only.drat', 'bytes': len(proof), 'sha256': sha(proof)},
        'cnf_gzip': meta(path),
        'cnf': {'restored_path': 'complete-c3333.cnf', 'bytes': len(cnf), 'sha256': sha(cnf)},
        'checker_source': meta(OUT / 'drat-trim.c'),
        'checker_repository': 'https://github.com/marijnheule/drat-trim',
        'checker_revision': '2e3b2dc0ecf938addbd779d42877b6ed69d9a985',
        'source_modified': False,
        'transport_roundtrip_verified': True,
        'remote_persistence': 'Prepared locally; no remote upload asserted by this manifest',
    }
    (OUT / 'certificate-manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
    print(json.dumps({'parts': len(parts), 'proof_gzip_bytes': len(compressed),
                      'cnf_gzip': meta(path), 'roundtrip': 'PASS'}, indent=2))


if __name__ == '__main__':
    main()
