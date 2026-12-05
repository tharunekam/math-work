"""Verify 21 new exterior incidence classes and their 234 signed-orbit consequences."""
import argparse
from array import array
from base64 import b64decode
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
import json
from pathlib import Path
import sys
import zlib

HERE = Path(__file__).resolve().parent
V = 2187
SIZE = (V*V + 7) // 8


def load(path):
    return json.loads((HERE / path).read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--groups', type=Path, required=True)
    args = parser.parse_args()
    doc = load('post-p1-affine-orbits.json')
    key_bytes = args.groups.read_bytes()
    assert sha256(key_bytes).hexdigest() == doc['group_sha256']
    key = array('I')
    key.frombytes(key_bytes)
    if sys.byteorder != 'little':
        key.byteswap()
    spec = spec_from_file_location('geometry', HERE / 'verify-nonvector-fragments.py')
    g = module_from_spec(spec)
    spec.loader.exec_module(g)
    root = load('direct-census.json')
    merged = load('bare-unconditional-merged-planes.json')
    fragments = g.checked_rows(root, merged, load('nonvector-fragments.json'))
    native = g.relations.geometry(root['sample_record'])
    positive = {key[f*V+x] for f,(_,points,_) in enumerate(fragments) for x in points}
    periods = load('conditional-period-classes.json')['steps']
    newer = load('conditional-forbidden-sums.json')
    assert 52 in {r[0] for r in newer['new_shorts']}
    def axes(points):
        return sorted({min(g.sub(x,y),g.sub(y,x)) for x,y in combinations(points,2)})
    def bytes_of(r):
        a = zlib.decompress(b64decode(r['bitmask_zlib_base64']))
        assert len(a) == SIZE and sha256(a).hexdigest() == r['bitmask_sha256']
        return a
    def mark(b,d,t):
        i = d*V+t
        b[i//8] |= 1 << (i%8)
    baseline = bytearray(SIZE)
    names = [s+'-forbidden-sums.json' for s in ('nonvector','bose','pencil','symmetric','implication','conditional')]
    for name in names+['peer-singleton-delta.json','signed-singleton-union.json','post-p1-class-orbits.json']:
        baseline = bytearray(x|y for x,y in zip(baseline,bytes_of(load(name))))
    for fact in merged['facts']:
        for d in fact['required_signed_differences']:
            mark(baseline,min(d,g.neg[d]),fact['possible_line_sum'])
    parent = '../nonvector-plane-1/native-pair-census/'
    for r in load(parent+'all-eighteen.json')['new_certificates']:
        for d in r['axes']:
            mark(baseline,d,r['t'])
    for d,t in load(parent+'native-intersections.json')['unique_new_forbidden_orbits']:
        for a in axes((0,d,g.sub(t,d))):
            mark(baseline,a,t)
    assert sha256(baseline).hexdigest() == doc['base_mask_sha256']
    assert sum(x.bit_count() for x in baseline) == doc['base_cells'] == 396551
    old_outside = set()
    for c,(name,id) in doc['known_exterior_inputs'].items():
        assert name == 'conditional-period-classes.json' and periods[id]['class_id'] == int(c)
        old_outside.add(int(c))
    for c,proof in doc['new_classes']:
        assert c not in positive
        if proof[0] == 'A':
            _,f,d,x,y,z = proof
            assert d == 52 and {x,y,z} == {x,g.add(x,d),g.sub(x,d)} and len({x,y,z}) == 3
            labels = [key[f*V+p] for p in (x,y,z)]
            assert c in labels and all(q==c or q in positive for q in labels)
        else:
            op,f,x,y,z,c0 = proof
            assert op == 'L' and c0 in old_outside and key[f*V+z] == c0
            assert len({x,y,z}) == 3 and native[g.sub(x,y)] == g.add(x,g.add(y,z))
            labels = [key[f*V+x],key[f*V+y]]
            assert c in labels and all(q==c or q in positive for q in labels)
    delta = bytearray(SIZE)
    for d,t,f,x,y,z,i in doc['positive_pairs']:
        assert x != y and x in fragments[f][1] and y in fragments[f][1]
        assert key[f*V+z] == doc['new_classes'][i][0] and t == g.add(x,g.add(y,z))
        A = axes((x,y,z))
        assert t and len(A)==3 and min(A)==d
        for a in A:
            k=a*V+t
            assert not ((baseline[k//8]|delta[k//8]) & (1<<(k%8)))
            mark(delta,a,t)
    assert delta == bytes_of(doc) and len(doc['positive_pairs']) == doc['new_long_orbits'] == 234
    union = bytes(a|b for a,b in zip(delta,baseline))
    assert sum(x.bit_count() for x in union) == 397253
    print('Verified 21 incidence classes, 234 long orbits, 702 new cells, 397253 in union.', sha256(union).hexdigest())


if __name__ == '__main__':
    main()
