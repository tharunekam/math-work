"""Replay translated-plane exclusions independently from a W102 checkout.

Usage: python3 replay-translated-closure.py translated-final-root.json translated-final-four-shorts.json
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

def edges(signed):
    result=[]
    for anchor in range(N):
        pairs=set()
        for direction,s in signed.items():
            for shift in (direction,NEG[direction]):
                a=add(anchor,shift); b=sub(s,add(anchor,a))
                assert len({anchor,a,b})==3
                pairs.add((min(a,b),max(a,b)))
        result.append(tuple(sorted(pairs)))
    return result

def signed_closure(flags,incidence):
    """Construct endpoint equivalence classes independently for each positive anchor."""
    for f in range(3481):
        start=f*N; row=memoryview(flags)[start:start+N]
        parent=list(range(N)); size=[1]*N; visited=set()
        def root(x):
            while parent[x]!=x:
                parent[x]=parent[parent[x]]; x=parent[x]
            return x
        while True:
            new=[i for i,v in enumerate(row) if v==1 and i not in visited]
            if not new:break
            visited.update(new)
            for i in new:
                for a,b in incidence[i]:
                    left,right=root(a),root(b)
                    if left==right:continue
                    if size[left]<size[right]:left,right=right,left
                    parent[right]=left;size[left]+=size[right]
            classes=[root(x) for x in range(N)]
            values=bytearray(N)
            for i,tag in enumerate(row):values[classes[i]]|=tag
            assert 3 not in values, (f,'opposite polarities')
            for i,l in enumerate(classes):row[i]=values[l]
        assert len(visited)<=27

def run(record,base):
    roots=record['root']
    assert roots in ([246581],[246581,1651185,1701486,1987983,2114829])
    signs=root_table(read(base/'short-domain/direct-census.json')['sample_record'])
    for h in roots:
        d,s=divmod(h,N)
        assert h==family(d,s)
        for a in arms(d,s):assert signs.setdefault(a,s)==s
    adjacency=edges(signs)
    flags=physical(base)
    validated=0
    for stage in record['stage_history']['stages']:
        assert sha(flags)==stage['input_sha256']
        n1,n2=flags.count(1),flags.count(2)
        signed_closure(flags,adjacency)
        assert sha(flags)==stage['signed_sha256']
        assert flags.count(1)-n1==stage['new_positive_from_signed_joins'] and flags.count(2)-n2==stage['new_exterior_from_signed_joins']
        total_1=total_2=0
        for eq in stage['transfers']:
            f,g,d=eq['f'],eq['g'],eq['d']; common=eq['common']
            assert 0<=g<=f<3481 and 0<=d<N and 3<=len(common)==len(set(common))<=4
            assert all(0<=u<N and flags[f*N+u]==flags[g*N+sub(u,d)]==1 for u in common)
            if len(common)==3:
                a,b,c=common
                axis=eq['signed_axis']; assert axis in {rep(sub(a,b)),rep(sub(b,c)),rep(sub(c,a))}
                assert axis in signs and signs[axis]!=add(a,add(b,c))
            change=[0,0,0]
            for x in range(N):
                a=f*N+x; b=g*N+sub(x,d)
                left,right=flags[a],flags[b]
                assert not(left and right and left!=right)
                if left and not right: flags[b]=left; change[left]+=1
                elif right and not left: flags[a]=right; change[right]+=1
            assert change[1:]==[eq['new_inside'],eq['new_outside']]
            total_1+=change[1];total_2+=change[2];validated+=1
        assert (total_1,total_2)==(stage['new_positive_from_equalities'],stage['new_exterior_from_equalities'])
        assert sha(flags)==stage['final_sha256']
    assert sha(flags)==record['final_signed_state_sha256']
    absolute=read(base/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638235.json')
    mask=zlib.decompress(decode(absolute['bitmask_zlib_base64']))
    assert sha(mask)=='3f5aa35610193a3e6105955bfa90ce3986a68437234c9e44ec8ed13c6a6c3584'
    body=decode(record['additional_rows_base64']); assert sha(body)==record['additional_rows_sha256']
    assert len(body)==20*record['addition']
    last=0;short=0
    for h,f,x,y,z in struct.iter_unpack('<5I',body):
        assert last<h and 0<=f<3481 and all(0<=i<N for i in (x,y,z)) and len({x,y,z})==3
        d,s=rep(sub(x,y)),add(x,add(y,z))
        assert h==family(d,s) and flags[f*N+x]==flags[f*N+y]==1 and flags[f*N+z]==2
        for a in arms(d,s):
            j=a*N+s;assert signs.get(a,s)==s and not mask[j//8]&(1<<(j%8))
        last=h;short+=s==0
    assert short==record['additional_short']
    return dict(roots=roots,validated_transfers=validated,proved_signed_families=len(body)//20,short=short,sha256=sha(flags))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packets',nargs='+',type=Path)
    args=parser.parse_args()
    corpus=next(p for p in Path(__file__).resolve().parents if p.name=='positive-323')
    for packet in args.packets:print(json.dumps(run(read(packet),corpus),sort_keys=True))
