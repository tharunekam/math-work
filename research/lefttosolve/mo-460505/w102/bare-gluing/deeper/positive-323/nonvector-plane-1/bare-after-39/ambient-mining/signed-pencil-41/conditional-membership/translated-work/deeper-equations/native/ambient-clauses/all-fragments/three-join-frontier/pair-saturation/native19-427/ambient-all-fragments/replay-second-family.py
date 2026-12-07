"""Verify short point derivations that exclude one companion to the D112 root.

First generate the immutable antecedent ledger with:
  node translated-closure.mjs four-shorts /tmp/fixed-waves.json /tmp/fixed-ledger.bin
Then run:
  python3 replay-second-family.py /tmp/fixed-ledger.bin <proof packet> [<additional packets> ...]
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


def main(ledger,paths,root):
    basis_file=root/'short-domain/direct-census.json'
    baseline=root_table(read(basis_file)['sample_record'])
    for h in [246581,1651185,1701486,1987983,2114829]:
        d,s=divmod(h,N)
        for a in arms(d,s):assert baseline.setdefault(a,s)==s
    physical=ledger.read_bytes()
    assert len(physical)==3481*N and sha(physical)=='87eeb3df3490dadedd89f609e6fa4f305490bac291370d27f876ab9c3e128594'
    absolute=read(root/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638235.json')
    mask=zlib.decompress(decode(absolute['bitmask_zlib_base64']))
    assert sha(mask)=='3f5aa35610193a3e6105955bfa90ce3986a68437234c9e44ec8ed13c6a6c3584'
    here=Path(__file__).resolve().parent
    prior=read(here/'translated-and-native-union.json')
    cap=read(here/'plane-capacity.json')
    excluded=set();key=0
    for step in leb(decode(prior['all'])):
        assert step>0; key+=step; excluded.add(key)
    added=decode(cap['projected_rows_base64'])
    assert sha(added)==cap['projected_rows_sha256']
    excluded.update(row[0] for row in struct.iter_unpack('<5I',added))
    assert len(excluded)==50977
    olds=excluded.copy(); count=conflicts=overfull=joins=0
    for path in paths:
        outer=read(path)
        for packet in outer.get('packets',[outer]):
            mark=packet['marked_plane']; assert 0<=mark<3481
            initial=physical[mark*N:(mark+1)*N]
            assert sha(initial)==packet['initial_marked_flags_sha256']
            body=decode(packet['encoded']); assert sha(body)==packet['rows_sha256']
            numbers=iter(leb(body)); key=0;local=0; kinds=[0,0,0];steps=0
            while True:
                delta=next(numbers,None)
                if delta is None:break
                assert delta>0; key+=delta
                assert key not in olds
                d,s=divmod(key,N)
                assert 0<d<N and 0<=s<N and s not in (d,NEG[d]) and family(d,s)==key
                signs=baseline.copy()
                for a in arms(d,s):
                    q=a*N+s
                    assert not mask[q//8]&(1<<(q%8)) and signs.setdefault(a,s)==s
                state=bytearray(initial)
                def signed(x,y,z):
                    assert 0<=x<N and 0<=y<N and 0<=z<N and len({x,y,z})==3
                    total=add(x,add(y,z))
                    # Signed directions describe one and the same unordered line.
                    assert all(signs.get(a)==total for a in (rep(sub(x,y)),rep(sub(y,z)),rep(sub(z,x))))
                kind,n=next(numbers),next(numbers); assert kind in (1,2);kinds[kind]+=1
                for _ in range(n):
                    anchor,u,v=next(numbers),next(numbers),next(numbers)
                    signed(anchor,u,v)
                    assert state[anchor]==1 and state[u] in (1,2) and state[v]==0
                    state[v]=state[u];steps+=1
                if kind==1:
                    x,y,z=next(numbers),next(numbers),next(numbers)
                    signed(x,y,z)
                    assert state[x]==1 and {state[y],state[z]}=={1,2}
                else:
                    inside={next(numbers) for _ in range(28)}
                    assert len(inside)==28 and all(0<=x<N and state[x]==1 for x in inside)
                excluded.add(key);local+=1
            assert local==packet['new_rejections'] and steps==packet['statistics']['signed_joins']
            assert kinds[1]==packet['statistics']['clashing_flags'] and kinds[2]==packet['statistics']['overfull']
            joins+=steps;conflicts+=kinds[1];overfull+=kinds[2];count+=local
    print(json.dumps(dict(certificates=count,unique_new=len(excluded)-len(olds),opposite_flags=conflicts,distinct_28_point_witnesses=overfull,point_derivations=joins),sort_keys=True))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('ledger',type=Path);parser.add_argument('packets',nargs='+',type=Path)
    args=parser.parse_args(); root=next(p for p in Path(__file__).resolve().parents if p.name=='positive-323')
    main(args.ledger,args.packets,root)
