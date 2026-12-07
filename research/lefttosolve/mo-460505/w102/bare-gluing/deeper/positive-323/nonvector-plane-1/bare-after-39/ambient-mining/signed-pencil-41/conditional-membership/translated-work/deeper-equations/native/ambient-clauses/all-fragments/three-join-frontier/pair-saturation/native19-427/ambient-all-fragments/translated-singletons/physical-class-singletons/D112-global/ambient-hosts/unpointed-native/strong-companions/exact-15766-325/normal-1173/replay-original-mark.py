"""Run the stock JavaScript verifier on one complete normal-1173 proof from a W102 checkout."""
import argparse
import base64
import hashlib
import json
import lzma
from pathlib import Path
import subprocess
import tempfile
import zlib


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require_hash(data, expected):
    if digest(data) != expected:
        raise ValueError(f'Expected SHA-256 {expected}, got {digest(data)}')
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mark', type=int, help='original mark identifier, for example 9277')
    parser.add_argument('--directory', type=Path, default=Path(__file__).resolve().parent,
                        help='normal-1173 directory in the source checkout')
    args = parser.parse_args()
    directory = args.directory.resolve()
    exact = directory.parent
    companions = exact.parent
    native = companions.parent
    manifest = json.loads((directory / 'proofs' / str(args.mark) / 'proof.json').read_bytes())
    if manifest['original_id'] != args.mark or manifest['open']:
        raise ValueError('Expected a complete proof for the requested mark')
    compressed = b''.join(
        require_hash(base64.b64decode((exact / piece['path']).read_bytes()), piece['sha256'])
        for piece in manifest['pieces']
    )
    tape = require_hash(zlib.decompress(require_hash(compressed, manifest['zlib_sha256'])), manifest['raw_sha256'])
    if len(tape) != manifest['size']:
        raise ValueError('Wrong preorder length')
    catalogue = json.loads((native / 'unpointed-catalogue.json').read_bytes())
    geometry = zlib.decompress(base64.b64decode(catalogue['files']['full-unpointed.txt']['zlib_base64']))
    signed = lzma.decompress(base64.b64decode((companions / 'signed-families.txt.xz.base64').read_bytes()))
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        (tmp / 'full-unpointed.txt').write_bytes(geometry)
        (tmp / 'signed-families.txt').write_bytes(signed)
        (tmp / 'full.bin').write_bytes(tape)
        verifier = subprocess.check_output([
            'node', '--max-old-space-size=192', exact / 'check-preorder.mjs', tmp / 'full-unpointed.txt',
            companions / 'constraints.txt', tmp / 'signed-families.txt', tmp / 'full.bin', str(args.mark)
        ])
    result = json.loads(verifier)
    if (result['preorder_sha256'] != manifest['raw_sha256'] or result['nodes'] != len(tape)
            or result['empty_mandatory_domains'] != manifest['direct_cpp_replay']['empty_groups']):
        raise ValueError('The stock verifier disagrees with the recorded proof')
    print(json.dumps({'original_mark': args.mark, **result}, sort_keys=True))


if __name__ == '__main__':
    main()
