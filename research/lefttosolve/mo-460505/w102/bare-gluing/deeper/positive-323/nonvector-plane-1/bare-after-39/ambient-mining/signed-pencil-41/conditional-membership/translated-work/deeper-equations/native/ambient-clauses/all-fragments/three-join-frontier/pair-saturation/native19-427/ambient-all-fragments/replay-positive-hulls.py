"""Audit positive-hull coordinate contradictions against the bare specimen.

Usage: python3 replay-positive-hulls.py receipt.json [receipt.json ...]
The fixed input has 638376 signed cells; overlapping geometries or keys across
multiple independent ranges are deduplicated in the displayed union.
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


def main(paths,base):
    original=root_table(read(base/'short-domain/direct-census.json')['sample_record'])
    raw_flags=physical(base)
    old=read(base/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638235.json')
    absolute=bytearray(zlib.decompress(decode(old['bitmask_zlib_base64'])))
    assert sha(absolute)=='3f5aa35610193a3e6105955bfa90ce3986a68437234c9e44ec8ed13c6a6c3584'
    here=Path(__file__).resolve().parent
    for w in read(here/'absolute-bare-47-families.json')['proofs']:
        for a in w['hypothetical_orbit']:
            j=a*N+w['total']; assert not absolute[j//8]&(1<<(j%8)); absolute[j//8]|=1<<(j%8)
    assert sha(absolute)=='09380d3bca1edbc6da229da7e50cc64e85ac5dc0b36656932df348e70a6a855f'
    union=absolute.copy();seen=set();marks=set();steps=exterior=overfull=0
    for path in paths:
        parent=read(path)
        for p in parent['packets']:
            f=p['mark'];assert 0<=f<3481
            marks.add(f)
            row=raw_flags[f*N:(f+1)*N]
            assert sha(row)==p['initial_sha256']
            data=decode(p['proof_data']); assert sha(data)==p['proof_sha256']
            it=iter(leb(data));key=0;count=one=two=joins=0
            while True:
                difference=next(it,None)
                if difference is None:break
                assert difference>0;key+=difference
                d,s=divmod(key,N);assert 0<d<N and family(d,s)==key and s not in (d,NEG[d])
                signs=original.copy()
                for a in arms(d,s):
                    j=a*N+s;assert not absolute[j//8]&(1<<(j%8)) and signs.setdefault(a,s)==s
                    union[j//8]|=1<<(j%8)
                kind,n=next(it),next(it);assert kind in (1,2)
                interior={next(it) for _ in range(n)}
                assert len(interior)==n and all(0<=x<N and row[x]==1 for x in interior)
                n=next(it)
                for _ in range(n):
                    x,y,z=(next(it) for _ in range(3))
                    assert x in interior and y in interior and x!=y and 0<=z<N and z not in interior
                    t=add(x,add(y,z))
                    assert signs[rep(sub(x,y))]==signs[rep(sub(y,z))]==signs[rep(sub(z,x))]==t
                    interior.add(z);joins+=1
                if kind==1:
                    x=next(it);assert x in interior and row[x]==2;one+=1
                else:assert len(interior)>=28;two+=1
                count+=1;seen.add(key)
            assert (count,one,two,joins)==(p['excluded'],p['old_exterior'],p['at_least_28'],p['successful_joins'])
            exterior+=one;overfull+=two;steps+=joins
    print(json.dumps(dict(marks=len(marks),unique_families=len(seen),traces_hitting_bare_exterior=exterior,traces_containing_28=overfull,checked_positive_steps=steps,union_of_supplied_receipts=sum(v.bit_count() for v in union),union_sha256=sha(union)),sort_keys=True))
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('receipt',nargs='+',type=Path)
    args=parser.parse_args();base=next(p for p in Path(__file__).resolve().parents if p.name=='positive-323')
    main(args.receipt,base)
