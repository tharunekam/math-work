"""Check single signed obstructions obtained by identifying two translated planes.

Usage: python3 replay-negative-triangle.py receipt.json [more.json ...]

The signed-negative premise is read only from the fixed, prior 653133-cell
ledger. When supplied, a direct original-coordinate proof is checked as well.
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


def run(proofs,base):
    signed_old=root_table(read(base/'short-domain/direct-census.json')['sample_record'])
    flags=physical(base);here=next(p for p in Path(__file__).resolve().parents if (p/'absolute-complete-3481.json').is_file())
    old=read(here/'absolute-complete-3481.json');mask=bytearray(zlib.decompress(decode(old['bitmask_zlib_base64'])))
    assert sha(mask)=='9fea842a67b5f8cd5791457c6a0046531d5f0d4fa423295d68f4411d58844cc6'
    previous=mask.copy();distinct=set();joins=total=0
    for filename in proofs:
        item=read(filename)
        witnesses=item['witnesses'] if 'witnesses' in item else item['one_sided']['witnesses']+item['two_sided']['witnesses']
        for p in witnesses:
            h=p['family'];d,s=divmod(h,N);assert family(d,s)==h and s not in (d,NEG[d])
            signs=signed_old.copy()
            for a in arms(d,s):
                j=a*N+s;assert signs.setdefault(a,s)==s and not previous[j//8]&(1<<(j%8));mask[j//8]|=1<<(j%8)
            f,g,t=p['first'],p['second'],p['shift'];assert 0<=f<3481 and 0<=g<3481 and 0<=t<N
            a,b=flags[f*N:(f+1)*N],flags[g*N:(g+1)*N]
            first={i for i,v in enumerate(a) if v==1};second={i for i,v in enumerate(b) if v==1}
            assert sorted(first)==p['original_first_points']
            def close(points,steps):
                for x,y,z in steps:
                    assert x in points and y in points and x!=y and 0<=z<N and z not in points
                    assert signs[rep(sub(x,y))]==signs[rep(sub(y,z))]==signs[rep(sub(z,x))]==add(x,add(y,z))
                    points.add(z)
                return len(steps)
            joins+=close(first,p['extra_positive_joins'])+close(second,p.get('second_positive_joins',[]))
            common=p['common_first_points'];assert len(common)==len(set(common)) and all(x in first and sub(x,t) in second for x in common)
            if len(common)==3:
                x,y,z=common;axis=p['mismatch_axis']
                assert axis in (rep(sub(x,y)),rep(sub(y,z)),rep(sub(x,z)))
                total_at_triple=add(x,add(y,z))
                if p.get('equality_reason')=='forbidden-sum':
                    k=axis*N+total_at_triple
                    assert previous[k//8] & (1<<(k%8)), "unproved obstruction used for noncollinearity"
                    premise=p['noncollinearity_proof']
                    assert family(axis,total_at_triple)==premise['h']
                    if premise['kind']=='direct':
                        pf=flags[N*premise['mark']:N*(premise['mark']+1)]
                        px,py,pz=premise['x'],premise['y'],premise['z']
                        assert pf[px]==pf[py]==1 and pf[pz]==2 and px!=py
                        assert add(px,add(py,pz))==total_at_triple
                        assert rep(sub(px,py)) in arms(axis,total_at_triple)
                    elif premise['kind']=='signed-hull':
                        pf=flags[N*premise['mark']:N*(premise['mark']+1)]
                        local={u for u in range(N) if pf[u]==1}
                        lines=signed_old.copy()
                        for pd in arms(axis,total_at_triple):
                            assert lines.setdefault(pd,total_at_triple)==total_at_triple
                        for px,py,pz in premise['joins']:
                            assert px!=py and px in local and py in local and pz not in local
                            assert lines[rep(sub(px,py))]==lines[rep(sub(py,pz))]==lines[rep(sub(pz,px))]==add(px,add(py,pz))
                            local.add(pz)
                        assert premise['end'] in local and pf[premise['end']]==2
                    else:
                        assert premise['kind']=='prior-absolute'
                else:
                    assert axis in signs and signs[axis]!=total_at_triple
            else:assert len(common)==4
            merged=first|{add(t,y) for y in second};joins+=close(merged,p.get('combined_steps',[]))
            if p.get('clash'):
                why,x,y=p['clash'];assert y==sub(x,t)
                if why=='first-inside-second-exterior':assert x in first and b[y]==2
                else:assert why=='first-exterior-second-inside' and y in second and a[x]==2
            elif p.get('consequence') and p['consequence'][0]=='first-original-exterior':
                x=p['consequence'][1];assert x in merged and a[x]==2
            elif p.get('consequence') and p['consequence'][0]=='second-original-exterior':
                _,x,y=p['consequence'];assert x in merged and y==sub(x,t) and b[y]==2
            else:assert len(set(p['twenty_eight_union']))==28 and set(p['twenty_eight_union'])<=merged
            total+=1;distinct.add(h)
    print(json.dumps(dict(verified_proofs=total,unique_keys=len(distinct),known_positive_joins=joins,resulting_global_signed_count=sum(v.bit_count() for v in mask),sha256=sha(mask)),sort_keys=True))
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('receipt',nargs='+',type=Path)
    args=parser.parse_args();base=next(p for p in Path(__file__).resolve().parents if p.name=='positive-323')
    run(args.receipt,base)
