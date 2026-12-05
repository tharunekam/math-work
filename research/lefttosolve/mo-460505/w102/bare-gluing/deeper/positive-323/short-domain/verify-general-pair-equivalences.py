"""Replay physical two-point alignments and signed line obstructions for specimen 323."""
from array import array
from base64 import b64decode
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
from struct import Struct
import argparse
import json
import sys
import zlib

HERE = Path(__file__).resolve().parent
V = 2187
SIZE = (V*V+7)//8


def load(name):
    return json.loads((HERE / name).read_bytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--groups', type=Path, required=True)
    parser.add_argument('--initial-memberships', type=Path, required=True)
    parser.add_argument('--export-dir', type=Path)
    args = parser.parse_args()
    archive = load('general-pair-equivalences.json')
    data = zlib.decompress(b64decode(archive['data_zlib_base64']))
    assert sha256(data).hexdigest() == archive['bytes_sha256']
    raw = args.groups.read_bytes()
    assert sha256(raw).hexdigest() == 'ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    key = array('I')
    key.frombytes(raw)
    if sys.byteorder != 'little':
        key.byteswap()
    status = bytearray(args.initial_memberships.read_bytes())
    assert sha256(status).hexdigest() == '25603b839ca194c84ee882a831f3f7ec323ee20e20d3667d566f22753925e37f'
    spec = spec_from_file_location('geometry', HERE/'verify-nonvector-fragments.py')
    g = module_from_spec(spec)
    spec.loader.exec_module(g)
    root = load('direct-census.json')
    merged = load('bare-unconditional-merged-planes.json')
    F = [set(points) for _,points,_ in g.checked_rows(root,merged,load('nonvector-fragments.json'))]
    D = g.relations.geometry(root['sample_record'])
    def bit(m,a,t):
        n = a*V+t
        return bool(m[n//8] & (1<<(n%8)))
    def setbit(m,a,t):
        n = a*V+t
        m[n//8] |= 1<<(n%8)
    def axes(x,y,z):
        return sorted({min(g.sub(a,b),g.sub(b,a)) for a,b in combinations((x,y,z),2)})
    mask = bytearray(SIZE)
    masks = ('nonvector-forbidden-sums','bose-forbidden-sums','pencil-forbidden-sums','symmetric-forbidden-sums',
             'implication-forbidden-sums','conditional-forbidden-sums','peer-singleton-delta','signed-singleton-union',
             'post-p1-class-orbits','post-p1-affine-orbits')
    for n in masks:
        doc = load(n+'.json')
        m = zlib.decompress(b64decode(doc['bitmask_zlib_base64']))
        assert sha256(m).hexdigest() == doc['bitmask_sha256']
        mask = bytearray(a|b for a,b in zip(mask,m))
    parent = '../nonvector-plane-1/native-pair-census/'
    for entry in load(parent+'all-eighteen.json')['new_certificates']:
        for d in entry['axes']:
            setbit(mask,d,entry['t'])
    for entry in merged['facts']:
        for d in entry['required_signed_differences']:
            setbit(mask,min(d,g.neg[d]),entry['possible_line_sum'])
    singles = load(parent+'native-intersections.json')['unique_new_forbidden_orbits']
    singles += [[41,t] for t in load(parent+'pencil-41/census.json')['new_obstructions']]
    for d,t in singles:
        for a in axes(0,d,g.sub(t,d)):
            setbit(mask,a,t)
    assert sha256(mask).hexdigest() == '2daf59bafd0e72a56f964f019ea6955986e2851dd962d56aa9b4571dbbbd45d2'
    ns = set(load('nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52}
    def nonlinear(x,y,z):
        A = axes(x,y,z)
        t = g.add(x,g.add(y,z))
        return any((d in D and D[d]!=t) or (not t and d in ns) or bit(mask,d,t) for d in A)
    outside = [r[1] for r in load('integrated-implications.json')['steps']]
    outside += [r['class_id'] for r in load('conditional-period-classes.json')['steps']]
    outside += [r['class_id'] for r in load('conditional-intersection-classes.json')['newly_excluded_classes']]
    outside += [r['key'] for r in load('post-p1-class-orbits.json')['exclusions']]
    outside += [c for c,_ in load('post-p1-affine-orbits.json')['new_classes']]
    for c in outside:
        assert status[c]!=1
        status[c]=2
    links = {}
    def find(k):
        path=[]
        while k in links:
            path.append(k)
            k=links[k]
        for v in path:
            links[v]=k
        return k
    combined = {}
    edge = Struct('<7H')
    support = Struct('<6H')
    offset = 0
    for _ in range(archive['number_of_edges']):
        f,h,d,x,y,u,v = edge.unpack_from(data,offset)
        offset += edge.size
        assert d and d<g.neg[d] and x in F[f] and g.add(x,d) in F[f] and u in F[f]
        assert y in F[h] and g.add(y,d) in F[h] and v in F[h]
        assert len({x,g.add(x,d),u})==3 and len({y,g.add(y,d),v})==3
        assert nonlinear(x,g.add(x,d),u) and nonlinear(y,g.add(y,d),v)
        s = g.sub(x,y)
        # In the shared frame the hypotheses are v+s in P_f and u-s in P_h.
        # Either makes the two planes share a noncollinear triple and implies the other.
        a=find(key[f*V+g.add(v,s)])
        b=find(key[h*V+g.sub(u,s)])
        assert a!=b
        v0=combined.get(a,status[a])|combined.get(b,status[b])
        assert v0!=3
        a,b=min(a,b),max(a,b)
        links[b]=a
        combined[a]=v0
    desc = bytearray(SIZE)
    shorts=[]
    for _ in range(archive['number_of_orbits']):
        d,t,f,x,y,z = support.unpack_from(data,offset)
        offset += support.size
        assert x!=y and x in F[f] and y in F[f] and t==g.add(x,g.add(y,z))
        c=key[f*V+z]
        assert status[c]==0 and combined.get(find(c),status[find(c)])==2
        A = axes(x,y,z)
        assert d==min(A) and len(A)==(3 if t else 1)
        for a in A:
            assert not bit(mask,a,t) and not bit(desc,a,t)
            setbit(desc,a,t)
        if not t:
            shorts.append(d)
    assert offset==len(data) and sorted(shorts)==archive['new_short_directions']
    assert sha256(desc).hexdigest()==archive['new_mask_sha256']
    joined=bytes(a|b for a,b in zip(mask,desc))
    assert sha256(joined).hexdigest()==archive['union_sha256']
    count=Counter()
    for c in key:
        r=find(c)
        s=combined.get(r,status[r])
        count[status[c],s]+=1
    assert count[0,2]==31128 and count[0,1]==0
    assert sum(v.bit_count() for v in joined)==archive['union_cells']==439200
    if args.export_dir:
        args.export_dir.mkdir(parents=True,exist_ok=True)
        (args.export_dir/'signed-delta.bin').write_bytes(desc)
        (args.export_dir/'combined.bin').write_bytes(joined)
    print('Verified',archive['number_of_edges'],'plane-incidence equivalences,',count[0,2],
          'new exterior cells,',archive['number_of_orbits'],'signed orbits and',archive['union_cells'],'combined signed cells.')


if __name__=='__main__':
    main()
