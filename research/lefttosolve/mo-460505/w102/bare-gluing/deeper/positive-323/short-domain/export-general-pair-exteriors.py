"""Export all certified exterior point indicators after the arbitrary-pair incidence proof."""
import argparse
from array import array
from base64 import b64decode, b64encode
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from struct import Struct
import json
import sys
import zlib

HERE = Path(__file__).resolve().parent
V = 2187


def load(name):
    return json.loads((HERE/name).read_bytes())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--groups', required=True, type=Path)
    p.add_argument('--initial-memberships', required=True, type=Path)
    p.add_argument('--output', required=True, type=Path)
    args = p.parse_args()
    group_bytes = args.groups.read_bytes()
    assert sha256(group_bytes).hexdigest() == 'ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    key = array('I')
    key.frombytes(group_bytes)
    if sys.byteorder != 'little':
        key.byteswap()
    status = bytearray(args.initial_memberships.read_bytes())
    assert sha256(status).hexdigest() == '25603b839ca194c84ee882a831f3f7ec323ee20e20d3667d566f22753925e37f'
    for row in load('integrated-implications.json')['steps']:
        status[row[1]]=2
    for row in load('conditional-period-classes.json')['steps']+load('conditional-intersection-classes.json')['newly_excluded_classes']:
        status[row['class_id']]=2
    for row in load('post-p1-class-orbits.json')['exclusions']:
        status[row['key']]=2
    for c,_ in load('post-p1-affine-orbits.json')['new_classes']:
        status[c]=2
    cert=load('general-pair-equivalences.json')
    raw=zlib.decompress(b64decode(cert['data_zlib_base64']))
    assert sha256(raw).hexdigest()==cert['bytes_sha256']=='0628ceb861f98d1731e586d41083f06400df0d3eb19a1baed2188c52fffc6d7f'
    spec=spec_from_file_location('geometry', HERE/'verify-nonvector-fragments.py')
    g=module_from_spec(spec)
    spec.loader.exec_module(g)
    links={}
    def find(x):
        while x in links:
            if links[x] in links:
                links[x]=links[links[x]]
            x=links[x]
        return x
    edge=Struct('<7H')
    for i in range(cert['number_of_edges']):
        f,h,d,x,y,u,v=edge.unpack_from(raw,i*edge.size)
        shift=g.sub(x,y)
        a=find(key[f*V+g.add(v,shift)])
        b=find(key[h*V+g.sub(u,shift)])
        assert a!=b
        a,b=min(a,b),max(a,b)
        links[b]=a
        status[a]|=status[b]
        assert status[a]!=3
    mask=bytearray((len(key)+7)//8)
    for i,c in enumerate(key):
        if status[find(c)]==2:
            mask[i//8]|=1<<(i%8)
    count=sum(b.bit_count() for b in mask)
    assert count==421514
    def outside(f,x):
        n=f*V+x
        return bool(mask[n//8]&(1<<(n%8)))
    p0=[x for x in range(V) if outside(1,g.add(x,123))]
    p1=[x for x in range(V) if outside(2,g.add(x,892))]
    assert len(p0)==410 and p1==load('p1-verified-outside-520.json')['proven_outside']
    doc={'sample':323,'rows':3481,'points_per_row':2187,'row_source':'nonvector-fragments.json',
         'encoding':'LSB-first. The bit numbered 2187*f+x asserts that physical point x is exterior to the certified fragment in row f in the archived translated coordinates.',
         'outside_cells':count,'bitmask_sha256':sha256(mask).hexdigest(),'bitmask_zlib_base64':b64encode(zlib.compress(mask,9)).decode(),
         'p0_original_coordinates':p0,'p1_original_coordinates_unchanged_at':520,
         'coordinate_offsets':{'p0':{'index':1,'add':123},'p1':{'index':2,'add':892}},
         'general_pair_evidence':'58dabcbc813aee6e728546cf5f483e5133065c25'}
    args.output.write_text(json.dumps(doc,separators=(',',':'))+'\n')
    print('Verified all 421514 exterior memberships, 410 for P0, 520 for P1.',doc['bitmask_sha256'])


if __name__=='__main__':
    main()
