"""Check the new signed families implied by the confirmed nonshort direction 1056."""
from argparse import ArgumentParser
from array import array
from base64 import b64decode
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
import json
from pathlib import Path
import sys
from zlib import decompress

HERE = Path(__file__).resolve().parent
N = 2187

def sha(x):
    return sha256(x).hexdigest()

def read(path):
    return json.loads(path.read_bytes())

def bit(data, index):
    return (data[index//8] >> (index%8)) & 1

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('work',type=Path,help='Output of prepare-conditional-triple-input.mjs')
    parser.add_argument('signed_616594',type=Path)
    parser.add_argument('--native-159',type=Path,default=HERE.parent/'template-bank/joint-independent/global-cap/native-exclusive-159.json')
    args=parser.parse_args()
    record=read(HERE/'post-conditional-short-1056.json')
    mask=bytearray(args.signed_616594.read_bytes())
    assert sha(mask)=='76e192814f7531280ebd228d747f337f0243847c3cb3023fd35cbeaebeb73c8b'
    for doc in [read(HERE/'universal-conditional-all-rows-mask.json'),read(args.native_159)]:
        data=decompress(b64decode(doc['bitmask_zlib_base64'],validate=True))
        assert len(data)==len(mask) and sha(data)==doc['bitmask_sha256']
        mask=bytearray(u|v for u,v in zip(mask,data))
    assert sha(mask)==record['prior_sha256']=='cba26fbafc013cb9da00e771040b4f687b364c99f880937db9492a90eb6d248e'
    assert bit(mask,1056*N)
    raw=(args.work/'after-labels.bin').read_bytes();assert sha(raw)=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'
    classes=array('I');classes.frombytes(raw)
    if sys.byteorder!='little':classes.byteswap()
    state=bytearray((args.work/'after-flags.bin').read_bytes())
    assert sha(state)=='07306449b173e5094b01e98bf7044bead3d1d68bb294808ac3188eed0ff7898e'
    for row in read(HERE/'universal-conditional-all-rows.json')['hypothetical_class_separations']:
        assert state[row[0]]==0
        state[row[0]]=2
    spec=spec_from_file_location('fragments',HERE/'verify-nonvector-fragments.py')
    g=module_from_spec(spec);spec.loader.exec_module(g)
    corpus=read(HERE/'direct-census.json')
    F=[set(x) for _,x,_ in g.checked_rows(corpus,read(HERE/'bare-unconditional-merged-planes.json'),read(HERE/'nonvector-fragments.json'))]
    D=g.relations.geometry(corpus['sample_record'])
    false=set()
    for c,rule,f,x,y,z,w in record['conditional_incidence_steps']:
        assert state[c]==0 and classes[c]==c and len({x,y,z})==3
        roots=[classes[N*f+p] for p in (x,y,z)]
        if rule=='affine':
            assert w==1056==min(g.sub(x,y),g.sub(y,x))
            assert g.add(x,g.add(y,z))==0
            assert c in roots and all(state[k]==1 or k==c for k in roots)
        else:
            assert rule=='join' and c in roots[:2] and all(state[k]==1 or k==c for k in roots[:2])
            assert D[g.sub(x,y)]==g.add(x,g.add(y,z)) and roots[2]==w and state[w]==2
        state[c]=2;false.add(c)
    delta=bytearray(len(mask));families=set()
    for d,t,f,x,y,z in record['new_witnesses']:
        assert {x,y}<=F[f] and len({x,y,z})==3 and classes[f*N+z] in false
        assert g.add(x,g.add(y,z))==t and t>0
        directions={min(g.sub(a,b),g.sub(b,a)) for a,b in combinations([x,y,z],2)}
        assert d==min(directions) and len(directions)==3 and (d,t) not in families
        assert D.get(min(t,g.neg[t]))!=0
        for a in directions:
            j=a*N+t
            assert D.get(a,t)==t and not bit(mask,j) and not bit(delta,j)
            delta[j//8]|=1<<(j%8)
        families.add((d,t))
    assert delta==decompress(b64decode(record['bitmask_zlib_base64'])) and sha(delta)==record['bitmask_sha256']
    combined=bytes(a|b for a,b in zip(mask,delta))
    assert sha(combined)==record['combined_sha256'] and sum(t.bit_count() for t in combined)==record['combined_signed_cells']
    assert sum(c in false for c in classes)==record['new_exterior_memberships']
    print(json.dumps({'conditional_point_classes':len(false),'new_exteriors':record['new_exterior_memberships'],
                      'new_signed_families':len(families),'combined_signed_cells':record['combined_signed_cells'],
                      'combined_sha256':sha(combined)}))
if __name__=='__main__':main()
