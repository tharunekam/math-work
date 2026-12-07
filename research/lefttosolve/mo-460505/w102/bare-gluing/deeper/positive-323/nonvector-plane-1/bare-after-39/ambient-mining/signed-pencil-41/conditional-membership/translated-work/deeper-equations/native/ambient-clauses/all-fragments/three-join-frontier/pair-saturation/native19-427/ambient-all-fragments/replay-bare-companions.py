"""Replay singleton and binary signed exclusions against the original specimen-323 signed values and bare flags.

Usage: python3 replay-bare-companions.py absolute-bare-22-families.json [one-short-companions.json]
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


def replay_single(cases,base,body):
    old=root_table(read(base/'short-domain/direct-census.json')['sample_record'])
    n=0;checked=0;bits=set()
    for c in cases:
        h=c['key'];d,s=divmod(h,N)
        row=body[c['mark']*N:(c['mark']+1)*N]
        labels=old.copy(); flags={}
        for x,v in c['original_incidence']:
            assert 0<=x<N and row[x]==v in (1,2);flags[x]=v
        for axis,total in c['original_signs']:assert old[axis]==total
        assert d==c['direction'] and s==c['total'] and family(d,s)==h
        assert set(c['hypothetical_orbit'])==arms(d,s) and len(arms(d,s))==3
        for axis in arms(d,s):
            assert labels.setdefault(axis,s)==s;bits.add(axis*N+s)
        for x,y,z,axis,total,polarity in c['line_steps']:
            assert len({x,y,z})==3 and flags[x]==1 and flags[y]==polarity and z not in flags
            assert labels[rep(sub(x,y))]==labels[rep(sub(y,z))]==labels[rep(sub(z,x))]==add(x,add(y,z))==total
            assert axis==rep(sub(x,y))
            flags[z]=polarity;checked+=1
        x,y,z,axis,t,a,b=c['terminal']
        assert len({x,y,z})==3 and flags[x]==1 and flags[y]==a and flags[z]==b and {a,b}=={1,2}
        assert axis==rep(sub(x,y)) and labels[axis]==labels[rep(sub(y,z))]==labels[rep(sub(z,x))]==add(x,add(y,z))==t
        n+=1
    return n,checked,bits

def replay_binary(packet,base,body):
    old=root_table(read(base/'short-domain/direct-census.json')['sample_record'])
    raw=decode(packet['encoded']);assert sha(raw)==packet['sha256']
    values=iter(leb(raw));total=joins=0
    while True:
        short=next(values,None)
        if short is None:break
        h,f,kind,number=(next(values) for _ in range(4))
        signs=old.copy();assert short in (1651185,1701486,1987983,2114829) and 0<=f<3481 and kind in (1,2)
        for key in (short,h):
            d,s=divmod(key,N);assert key==family(d,s) and s not in (d,NEG[d])
            for axis in arms(d,s):assert signs.setdefault(axis,s)==s
        state=bytearray(body[f*N:(f+1)*N])
        def line(x,y,z):
            assert len({x,y,z})==3 and 0<=min(x,y,z)<=max(x,y,z)<N
            assert signs[rep(sub(x,y))]==signs[rep(sub(y,z))]==signs[rep(sub(z,x))]==add(x,add(y,z))
        for _ in range(number):
            x,y,z=(next(values) for _ in range(3));line(x,y,z)
            assert state[x]==1 and state[y] and not state[z]
            state[z]=state[y];joins+=1
        if kind==1:
            x,y,z=(next(values) for _ in range(3));line(x,y,z)
            assert state[x]==1 and {state[y],state[z]}=={1,2}
        else:
            points={next(values) for _ in range(28)}
            assert len(points)==28 and all(state[x]==1 for x in points)
        total+=1
    assert (total,joins)==(packet['total'],packet['signed_joins'])
    return total,joins

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('singleton',type=Path);parser.add_argument('binary',type=Path,nargs='?')
    args=parser.parse_args();root=next(p for p in Path(__file__).resolve().parents if p.name=='positive-323');body=physical(root)
    cert=read(args.singleton);n,joins,bits=replay_single(cert['proofs'],root,body)
    path=root/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638235.json'
    absolute=read(path);mask=bytearray(zlib.decompress(decode(absolute['bitmask_zlib_base64'])))
    assert sha(mask)==cert['previous_absolute_sha256'] and len(bits)==cert['extra_signed_cells']
    for k in bits:
        assert not mask[k//8]&(1<<(k%8));mask[k//8]|=1<<(k%8)
    assert sha(mask)==cert['new_absolute_sha256'] and sum(v.bit_count() for v in mask)==cert['new_absolute_count']
    print(json.dumps(dict(singletons=n,physical_joins=joins,new_absolute_signed_cells=len(bits),absolute_sha256=sha(mask)),sort_keys=True))
    if args.binary:
        number,steps=replay_binary(read(args.binary),root,body)
        print(json.dumps(dict(binary_exclusions=number,signed_joins=steps),sort_keys=True))
