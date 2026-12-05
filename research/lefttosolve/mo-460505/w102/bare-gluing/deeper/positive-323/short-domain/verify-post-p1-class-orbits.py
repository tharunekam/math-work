"""Verify the additional signed orbit exclusions against the pinned geometry and canonical incidence classes."""
import argparse
from array import array
from base64 import b64decode
from hashlib import sha256
import importlib.util
from itertools import combinations
import json
from pathlib import Path
import sys
import zlib

HERE = Path(__file__).resolve().parent
ORDER = 2187
SIZE = (ORDER ** 2 + 7) // 8


def load(name):
    return json.loads((HERE / name).read_bytes())


def read_mask(doc):
    raw = zlib.decompress(b64decode(doc['bitmask_zlib_base64']))
    if len(raw) != SIZE or sha256(raw).hexdigest() != doc['bitmask_sha256']:
        raise ValueError('Mask or digest differs from the receipt')
    return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--groups', type=Path, required=True)
    args = parser.parse_args()
    cert = load('post-p1-class-orbits.json')
    raw = args.groups.read_bytes()
    assert sha256(raw).hexdigest() == cert['sources']['key_sha256']
    groups = array('I')
    groups.frombytes(raw)
    if sys.byteorder != 'little':
        groups.byteswap()
    spec = importlib.util.spec_from_file_location('geometry', HERE / 'verify-nonvector-fragments.py')
    geom = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(geom)
    info = load('direct-census.json')
    merged = load('bare-unconditional-merged-planes.json')
    fragments = geom.checked_rows(info, merged, load('nonvector-fragments.json'))
    assert len(groups) == ORDER * len(fragments)
    baseline = bytearray(SIZE)
    def setbit(target, axis, total):
        n = axis * ORDER + total
        target[n // 8] |= 1 << (n % 8)
    def getbit(target, axis, total):
        n = axis * ORDER + total
        return bool(target[n // 8] & (1 << (n % 8)))
    def arms(x,y,z):
        return sorted({min(geom.sub(p,q), geom.sub(q,p)) for p,q in combinations((x,y,z),2)})
    names = [s+'-forbidden-sums.json' for s in ('nonvector','bose','pencil','symmetric','implication','conditional')]
    for name in names + ['peer-singleton-delta.json','signed-singleton-union.json']:
        raw = read_mask(load(name))
        assert not any(a & b for a,b in zip(baseline,raw))
        baseline = bytearray(a | b for a,b in zip(baseline,raw))
    outside = set(load('p1-verified-outside-520.json')['proven_outside'])
    assert len(outside) == 520
    implications = load('conditional-self-lines.json')['implications']
    parent = load('../nonvector-plane-1/native-pair-census/all-eighteen.json')['new_certificates']
    for entry in parent:
        axes, total = entry['axes'], entry['t']
        axis = min(axes)
        assert len(axes) == 3 and sorted(axes) == arms(0, axis, geom.sub(total, axis))
        for d in axes:
            assert not getbit(baseline,d,total)
            setbit(baseline,d,total)
    assert sha256(baseline).hexdigest() == '1b861f74c668e004242fa0ff9a26b92cafe5dc274599b28bfbebd6efcf846610'
    for entry in merged['facts']:
        for d in entry['required_signed_differences']:
            setbit(baseline,min(d,geom.neg[d]),entry['possible_line_sum'])
    assert sha256(baseline).hexdigest() == cert['input_mask_sha256']
    assert sum(b.bit_count() for b in baseline) == cert['input_cells'] == 395468

    for entry in cert['exclusions']:
        key = entry['key']
        kind, index = entry['source']
        if kind == 'p1':
            assert index in outside and key == groups[2*ORDER + geom.add(index,892)]
        else:
            assert kind == 'impossible_signed_line'
            imp = implications[index]
            assert key == imp['c'] and any(getbit(baseline,d,imp['t']) for d in imp['arms'])
    new = bytearray(SIZE)
    verified = 0
    for axis,total,f,x,y,z,w in cert['supports']:
        assert x != y and x in fragments[f][1] and y in fragments[f][1]
        assert groups[f*ORDER+z] == cert['exclusions'][w]['key']
        assert geom.add(x,geom.add(y,z)) == total
        axes = arms(x,y,z)
        assert total and len(axes) == 3 and axis == min(axes)
        for d in axes:
            assert not getbit(baseline,d,total) and not getbit(new,d,total)
            setbit(new,d,total)
        verified += 1
    assert new == read_mask(cert) and verified == cert['new_long_orbits'] == 340
    joined = bytes(a|b for a,b in zip(baseline,new))
    assert sum(b.bit_count() for b in joined) == 396488
    print('Verified 340 new long orbits, 1020 cells, 396488 total.', sha256(joined).hexdigest())


if __name__ == '__main__':
    main()
