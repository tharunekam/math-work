#!/usr/bin/env python3
"""Verify or restore the exact checked input and compact proof, offline.

Usage: python restore_certificate.py --verify-only
       python restore_certificate.py [--output-directory PATH]
No network request, solver or checker is executed by this helper.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import zlib

HERE = Path(__file__).resolve().parent
MAX_PROOF = 64_367_174
MAX_CNF = 7_799_876


def sha(data):
    return hashlib.sha256(data).hexdigest()


def safe_read(entry, cap):
    name = entry['path']
    if Path(name).name != name or name in ('', '.', '..'):
        raise ValueError('Unsafe input path')
    p = HERE / name
    if p.is_symlink() or not p.is_file() or p.stat().st_size > cap:
        raise ValueError('Invalid source file')
    data = p.read_bytes()
    if len(data) != entry['bytes'] or sha(data) != entry['sha256']:
        raise ValueError('Source hash mismatch: '+name)
    return data


def decode(data, entry, cap):
    if not 0 <= entry['bytes'] <= cap:
        raise ValueError('Decoded size exceeds limit')
    dec = zlib.decompressobj(31)
    raw = dec.decompress(data, cap+1)
    if len(raw) > cap or dec.unconsumed_tail or not dec.eof or dec.unused_data:
        raise ValueError('Invalid, oversized or trailing gzip data')
    if len(raw) != entry['bytes'] or sha(raw) != entry['sha256']:
        raise ValueError('Decoded hash mismatch')
    return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify-only', action='store_true')
    parser.add_argument('--output-directory', type=Path, default=HERE)
    args = parser.parse_args()
    manifest = json.loads((HERE / 'certificate-manifest.json').read_text())
    parts = manifest['proof_parts_in_order']
    if [p['path'] for p in parts] != [f'proof-gzip.part-{i:03d}' for i in range(5)]:
        raise ValueError('Unexpected proof part inventory/order')
    packed = b''.join(safe_read(p, 4*1024*1024) for p in parts)
    if len(packed) != manifest['proof_gzip']['bytes'] or sha(packed) != manifest['proof_gzip']['sha256']:
        raise ValueError('Combined proof archive mismatch')
    proof = decode(packed, manifest['proof'], MAX_PROOF)
    cnf = decode(safe_read(manifest['cnf_gzip'], 8*1024*1024), manifest['cnf'], MAX_CNF)
    safe_read(manifest['checker_source'], 128*1024)
    outputs = [('addition-only.drat', proof), ('complete-c3333.cnf', cnf)]
    written = 0
    if not args.verify_only:
        destination = args.output_directory
        if destination.is_symlink():
            raise ValueError('Refusing a symlink output directory')
        destination.mkdir(parents=True, exist_ok=True)
        destination = destination.resolve()
        for name, data in outputs:
            path = destination / name
            if path.is_symlink() or (path.exists() and (not path.is_file() or path.read_bytes() != data)):
                raise ValueError('Refusing to replace a differing existing output: '+name)
        needed = sum(len(data) for name, data in outputs if not (destination/name).exists())
        if shutil.disk_usage(destination).free < needed + 512*1024*1024:
            raise ValueError('Insufficient space with 512 MiB reserve')
        for name, data in outputs:
            path = destination / name
            if not path.exists():
                with path.open('xb') as stream:
                    stream.write(data)
                written += 1
    print(json.dumps({'transport_verified': True, 'proof_bytes': len(proof),
                      'proof_sha256': sha(proof), 'cnf_bytes': len(cnf), 'cnf_sha256': sha(cnf),
                      'written': written, 'checker_executed': False,
                      'kernel_checked': False, 'official_checked': False}, indent=2))


if __name__ == '__main__':
    main()
