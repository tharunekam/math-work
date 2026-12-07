"""Check the 27-point plane capacity exclusions directly from positive coordinates and signed lines.

Run: python3 replay-plane-capacity.py plane-capacity.json translated-and-native-union.json
"""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import zlib

N=2187
POWERS=(1,3,9,27,81,243,729)
TILES=[[sum((a//k+b//k)%3*k for k in POWERS[:4]) for b in range(81)] for a in range(81)]
def add(a,b):return TILES[a%81][b%81]+81*TILES[a//81][b//81]
NEG=[add(a,a) for a in range(N)]
def sub(a,b):return add(a,NEG[b])
def rep(a):return min(a,NEG[a])
def arms(d,s):return {rep(d),rep(add(d,s)),rep(sub(d,s))}
def family(d,s):return min(arms(d,s))*N+s
def sha(data):return hashlib.sha256(data).hexdigest()
def read(path):return json.loads(path.read_bytes())
def decode(b64):return base64.b64decode(b64,validate=True)
def leb(data):
    value=0;shift=0
    for byte in data:
        value|=(byte&127)<<shift
        if byte&128:
            shift+=7
            assert shift<=35
        else:
            yield value;value=shift=0
    assert shift==0
def rows(data,n):
    it=iter(leb(data))
    while True:
        first=next(it,None)
        if first is None:return
        row=[first]
        for _ in range(n-1):row.append(next(it))
        yield row

def root_table(sample):
    table={1:0}
    for triple in sample['specification']:
        points=[3*int(''.join(map(str,sample['rows'][i])),3)+(sample['phases'][i]+int(j==2))%3 for j,i in enumerate(triple)]
        total=add(points[0],add(points[1],points[2]))
        for x in points:
            for y in points:
                if x!=y:assert table.setdefault(rep(sub(x,y)),total)==total
    assert len(table)==109
    return table

import struct

def physical(base):
    data=bytearray()
    for first in (0,1150,2300,3450):
        record=read(base/f'short-domain/bare-physical-flags-{first}.json')
        block=zlib.decompress(decode(record['flags_zlib_base64']))
        assert record['plane_start']==first and len(block)==N*record['planes'] and sha(block)==record['sha256']
        data.extend(block)
    overlay=read(base/'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json')
    assert sha(data)==overlay['baseline_sha256']
    for p in overlay['new_exterior_indices']:
        assert not data[p]
        data[p]=2
    assert sha(data)=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    return data


def main(rec,prior,base):
    args=rec['condition']
    assert args==[246581,1651185,1701486,1987983,2114829]
    signs=root_table(read(base/'short-domain/direct-census.json')['sample_record'])
    for key in args:
        d,s=divmod(key,N)
        for a in arms(d,s):assert signs.setdefault(a,s)==s
    raw=physical(base)
    assert sha(raw)==rec['known_physical_sha256']
    flags={}
    for mark in rec['marks']:
        f=mark['marked_plane']; assert f not in flags and 0<=f<3481
        row=memoryview(raw)[f*N:(f+1)*N]
        positive=set(mark['initial_positive'])
        assert len(positive)==len(mark['initial_positive']) and all(0<=v<N and row[v]==1 for v in positive)
        for anchor,u,v,d,s,polarity in mark['signed_positive_joins']:
            assert polarity==1 and anchor in positive and u in positive and 0<=v<N and v not in positive
            assert len({anchor,u,v})==3 and d in {rep(sub(anchor,u)),rep(sub(anchor,v)),rep(sub(u,v))}
            assert signs[d]==add(anchor,add(u,v))==s
            positive.add(v)
        assert positive==set(mark['known_inside']) and len(positive)==len(mark['known_inside'])
        head=mark['component_start'];assert 0<=head<N and head not in positive
        component={head}
        for anchor,u,v,d,s in mark['tree']:
            assert anchor in positive and u in component and 0<=v<N and v not in positive and v not in component
            assert len({anchor,u,v})==3 and d in {rep(sub(anchor,u)),rep(sub(anchor,v)),rep(sub(u,v))}
            assert signs[d]==add(anchor,add(u,v))==s
            component.add(v)
        assert len(component)==mark['component_count'] and component.isdisjoint(positive)
        assert len(component)+len(positive)==mark['forced_total_if_inside']>27
        flags[f]=(positive,component)
    assert len(flags)==27 and sum(len(v[1]) for v in flags.values())==rec['exterior']==888
    mask_obj=read(base/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638235.json')
    mask=zlib.decompress(decode(mask_obj['bitmask_zlib_base64']))
    assert sha(mask)=='3f5aa35610193a3e6105955bfa90ce3986a68437234c9e44ec8ed13c6a6c3584'
    older=set();h=0
    for d in leb(decode(prior['all'])):
        assert d>0; h+=d; older.add(h)
    assert len(older)==prior['conditional_canonical_count']==50594
    data=decode(rec['projected_rows_base64']); assert sha(data)==rec['projected_rows_sha256']
    last=0; count=shorts=0
    for h,f,x,y,z in struct.iter_unpack('<5I',data):
        positive,outside=flags[f]
        assert h>last and h not in older and x in positive and y in positive and x!=y and z in outside
        d,s=rep(sub(x,y)),add(x,add(y,z)); assert family(d,s)==h and s not in (d,NEG[d])
        for a in arms(d,s):
            q=a*N+s; assert signs.get(a,s)==s and not mask[q//8]&(1<<(q%8))
        last=h; count+=1; shorts+=s==0
    assert (count,shorts)==(rec['new_root_families'],rec['new_short'])
    assert 3*count-2*shorts==rec['minimum_new_signed_cells']
    print(json.dumps(dict(planes=len(flags),forced_outside=rec['exterior'],new_families=count,shorts=shorts,new_signed_cells=3*count-2*shorts),sort_keys=True))
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packet',type=Path);parser.add_argument('previous_union',type=Path)
    args=parser.parse_args()
    corpus=next(p for p in Path(__file__).resolve().parents if p.name=='positive-323')
    main(read(args.packet),read(args.previous_union),corpus)
