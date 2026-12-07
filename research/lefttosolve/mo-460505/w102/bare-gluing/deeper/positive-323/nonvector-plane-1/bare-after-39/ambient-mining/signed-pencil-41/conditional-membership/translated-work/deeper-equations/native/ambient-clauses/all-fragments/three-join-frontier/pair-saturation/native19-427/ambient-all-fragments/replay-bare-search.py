"""Independently check original-coordinate singleton obstructions from bare marked planes.

Usage: python3 replay-bare-search.py <one-or-more bare-range receipts>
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


def go(base,paths):
    original=root_table(read(base/'short-domain/direct-census.json')['sample_record'])
    physical_flags=physical(base)
    old=read(base/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638235.json')
    absolute=bytearray(zlib.decompress(decode(old['bitmask_zlib_base64'])))
    assert sha(absolute)=='3f5aa35610193a3e6105955bfa90ce3986a68437234c9e44ec8ed13c6a6c3584'
    here=Path(__file__).resolve().parent
    promoted=read(here/'absolute-bare-47-families.json')
    for w in promoted['proofs']:
        for a in w['hypothetical_orbit']:
            j=a*N+w['total'];assert not absolute[j//8]&(1<<(j%8));absolute[j//8]|=1<<(j%8)
    assert sha(absolute)=='09380d3bca1edbc6da229da7e50cc64e85ac5dc0b36656932df348e70a6a855f'
    unified=absolute.copy();keys=set();all_marks=set();new=0;negative=0;overfull=0;joins=0
    for path in paths:
        receipt=read(path)
        for p in receipt['packets']:
            f=p['marked_plane'];assert 0<=f<3481 and f not in all_marks;all_marks.add(f)
            row=physical_flags[f*N:(f+1)*N]
            if 'original_marked_flags_sha256' in p:assert sha(row)==p['original_marked_flags_sha256']
            for x,y,z,d,total,polarity in p.get('original_signed_closure',[]):
                assert 0<=min(x,y,z)<=max(x,y,z)<N and len({x,y,z})==3
                assert original[rep(sub(x,y))]==original[rep(sub(y,z))]==original[rep(sub(z,x))]==total==add(x,add(y,z)) and d in (rep(sub(x,y)),rep(sub(y,z)),rep(sub(z,x)))
                assert row[x]==1 and row[y]==polarity in (1,2) and not row[z]
                row[z]=polarity
            assert sha(row)==p['initial_marked_flags_sha256']
            code=decode(p['encoded']);assert sha(code)==p['rows_sha256']
            it=iter(leb(code));h=0;n=0;stats=[0,0,0];steps=0
            while True:
                delta=next(it,None)
                if delta is None:break
                assert delta>0;h+=delta
                d,s=divmod(h,N);assert 0<d<N and s not in (d,NEG[d]) and family(d,s)==h
                signs=original.copy()
                for a in arms(d,s):
                    j=a*N+s;assert not absolute[j//8]&(1<<(j%8)) and signs.setdefault(a,s)==s
                    if not unified[j//8]&(1<<(j%8)):unified[j//8]|=1<<(j%8);new+=1
                state=row.copy()
                def line(x,y,z):
                    assert 0<=min(x,y,z)<=max(x,y,z)<N and len({x,y,z})==3
                    assert signs[rep(sub(x,y))]==signs[rep(sub(y,z))]==signs[rep(sub(z,x))]==add(x,add(y,z))
                kind,k=next(it),next(it);assert kind in (1,2);stats[kind]+=1
                for _ in range(k):
                    x,y,z=(next(it) for _ in range(3));line(x,y,z)
                    assert state[x]==1 and state[y] in (1,2) and state[z]==0
                    state[z]=state[y];steps+=1
                if kind==1:
                    x,y,z=(next(it) for _ in range(3));line(x,y,z)
                    assert state[x]==1 and {state[y],state[z]}=={1,2}
                else:
                    members={next(it) for _ in range(28)}
                    assert len(members)==28 and all(0<=x<N and state[x]==1 for x in members)
                keys.add(h);n+=1
            assert n==p['new_rejections'] and steps==p['statistics']['signed_joins']
            assert (stats[1],stats[2])==(p['statistics']['clashing_flags'],p['statistics']['overfull'])
            joins+=steps;negative+=stats[1];overfull+=stats[2]
    print(json.dumps(dict(marks=len(all_marks),unique_new_families=len(keys),new_directed_cells=new,absolute_count=638376+new,absolute_sha256=sha(unified),opposite_color_proofs=negative,overfull_proofs=overfull,checked_signed_joins=joins),sort_keys=True))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('packet',nargs='+',type=Path)
    args=parser.parse_args();root=next(p for p in Path(__file__).resolve().parents if p.name=='positive-323')
    go(root,args.packet)
