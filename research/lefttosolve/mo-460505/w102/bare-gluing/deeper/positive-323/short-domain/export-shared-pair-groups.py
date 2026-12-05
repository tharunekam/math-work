"""Rebuild the canonical incidence labels used by the vector-coset filter."""
import argparse
from array import array
from base64 import b64decode
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
from struct import Struct
import sys
import zlib

HERE = Path(__file__).resolve().parent
V = 2187


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--original-groups', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    raw = args.original_groups.read_bytes()
    assert sha256(raw).hexdigest() == 'ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    labels = array('I')
    labels.frombytes(raw)
    if sys.byteorder != 'little':
        labels.byteswap()
    spec = spec_from_file_location('geometry', HERE/'verify-nonvector-fragments.py')
    g = module_from_spec(spec)
    spec.loader.exec_module(g)
    first = json.loads((HERE/'general-pair-equivalences.json').read_bytes())
    second = json.loads((HERE/'general-pairs-second-census.json').read_bytes())
    third = json.loads((HERE/'general-pairs-third-census.json').read_bytes())
    proof = zlib.decompress(b64decode(first['data_zlib_base64']))
    assert sha256(proof).hexdigest() == '0628ceb861f98d1731e586d41083f06400df0d3eb19a1baed2188c52fffc6d7f'
    form = Struct('<7H')
    links = {}
    def root(k):
        while k in links:
            if links[k] in links:
                links[k] = links[links[k]]
            k = links[k]
        return k
    def merge(row):
        f,h,d,x,y,u,v = row
        shift = g.sub(x,y)
        a = root(labels[f*V+g.add(v,shift)])
        b = root(labels[h*V+g.sub(u,shift)])
        assert a != b
        links[max(a,b)] = min(a,b)
    for i in range(first['number_of_edges']):
        merge(form.unpack_from(proof,form.size*i))
    for row in second['canonical_edges'] + third['additional_equivalences']:
        merge(row)
    assert len(links) == 25645+665+284
    for i,k in enumerate(labels):
        if k in links:
            labels[i] = root(k)
    if sys.byteorder != 'little':
        labels.byteswap()
    args.output.parent.mkdir(exist_ok=True,parents=True)
    with args.output.open('wb') as target:
        labels.tofile(target)
    print(sha256(args.output.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()
