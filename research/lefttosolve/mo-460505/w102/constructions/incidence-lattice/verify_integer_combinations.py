"""Replay explicit integer generators of the incidence column lattice of eleven W102 samples."""
import argparse
import base64
import hashlib
import itertools
import json
import struct
import zlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CATALOGUE_BLOB = '5ef40b2fcd50d12856f7ec68df99b7134bb1e2ce'
SAMPLES = {1: [211, 219], 4: [248, 249], 5: [257], 7: [291, 293, 294, 296],
           8: [302], 9: [323]}


def local_blocks(record):
    blocks = {(3*i, 3*i + 1, 3*i + 2) for i in range(9)}
    for i, j, k in record['specification']:
        for h in range(3):
            blocks.add(tuple(sorted((3*i+h, 3*j+h, 3*k+(h+1)%3))))
    blocks = sorted(blocks)
    if len(blocks) != 117 or any(len(set(b)) != 3 or min(b)<0 or max(b)>26 for b in blocks):
        raise ValueError('Invalid local block list')
    pairs = [pair for block in blocks for pair in itertools.combinations(block, 2)]
    if len(set(pairs)) != len(pairs) or len(pairs) != 351:
        raise ValueError('The local system does not cover every pair exactly once')
    return blocks


def check(catalogue, witness_file):
    raw = catalogue.read_bytes()
    blob = hashlib.sha1(b'blob ' + str(len(raw)).encode() + bytes(1) + raw).hexdigest()
    if blob != CATALOGUE_BLOB:
        raise ValueError('Unexpected catalogue Git blob')
    records = json.loads(raw)['survivors']
    data = json.loads(witness_file.read_bytes())
    if data['catalogue_blob'] != blob or set(map(int, data['designs'])) != set(SAMPLES):
        raise ValueError('Unexpected witness coverage')
    for root, sample_ids in SAMPLES.items():
        item = data['designs'][str(root)]
        if item['samples'] != sample_ids:
            raise ValueError('Incorrect list of sample IDs')
        decoded = zlib.decompress(base64.b64decode(item['coefficients'], validate=True))
        if len(decoded) != 2*117*27 or hashlib.sha256(decoded).hexdigest() != item['sha256']:
            raise ValueError('Corrupt integer coefficient array')
        # 27 consecutive weight vectors of length 117. Python integers are unbounded.
        weights = struct.unpack('<3159h', decoded)
        for sample in sample_ids:
            record = records[sample]
            if (record['factorization'], record['infinity']) != (393, root):
                raise ValueError('Rooted factorization does not match the certificate')
            blocks = local_blocks(record)
            for j in range(27):
                column = [0]*27
                for i, block in enumerate(blocks):
                    value = weights[117*j + i]
                    for x in block:
                        column[x] += value
                expected = [3*int(x == 0) if j == 0 else int(x == j) - int(x == 0)
                            for x in range(27)]
                if column != expected:
                    raise ValueError(f'Incorrect integer product in sample {sample}, column {j}')
    return {'samples': sum(SAMPLES.values(), []), 'distinct_local_designs': 6,
            'coefficients_per_design': 3159, 'integer_matrix_entries_checked': 11*27*27,
            'conclusion': 'The local incidence lattices all contain 3e0 and ej-e0 for 1<=j<=26.'}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('catalogue', type=Path)
    p.add_argument('--witnesses', type=Path, default=ROOT/'integer-combinations.json')
    args = p.parse_args()
    print(json.dumps(check(args.catalogue, args.witnesses), sort_keys=True))
