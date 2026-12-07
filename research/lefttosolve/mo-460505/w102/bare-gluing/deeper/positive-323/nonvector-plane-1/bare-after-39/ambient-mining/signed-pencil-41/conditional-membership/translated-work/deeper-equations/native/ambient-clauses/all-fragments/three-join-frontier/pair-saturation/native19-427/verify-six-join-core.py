"""Replay all six signed lines and the translated-plane conflict in original coordinates.

Use prepare-membership-ledger.py and decode-native-59984.py from the W102
archive to produce physical-6118.bin, export.groups, native-initial.txt, and
native.bin in a working directory. Pass that directory and the proof JSON.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct

N=2187
POWERS=(1,3,9,27,81,243,729)
def add(a,b):return sum(((a//k+b//k)%3)*k for k in POWERS)
def neg(a):return add(a,a)
def sub(a,b):return add(a,neg(b))
def rep(a):return min(a,neg(a))
def family(d,s):return min(rep(d),rep(add(d,s)),rep(sub(d,s)))*N+s
def digest(path):
    with path.open('rb') as f:
        h=sha256()
        while block:=f.read(1048576):h.update(block)
    return h.hexdigest()
def replay(work,proof):
    assert proof['specimen']==323 and proof['additional_families']==[246581,1651185,3164589]
    flags=work/'physical-6118.bin';classes=work/'export.groups';bank=work/'native.bin'
    assert digest(flags)==proof['physical_flags_sha256']=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    assert digest(classes)==proof['frozen_class_id_sha256']=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    assert digest(bank)==proof['original_native_ledger_sha256']=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    baseline={family(*map(int,line.split())) for line in (work/'native-initial.txt').read_text().splitlines()}
    additional=set(proof['additional_families']);goals=[];sources=set()
    with flags.open('rb') as values,classes.open('rb') as keys:
        def cid(f,x):
            assert 0<=f<3481 and 0<=x<N
            keys.seek(4*(N*f+x));return struct.unpack('<I',keys.read(4))[0]
        for f,x in proof['frozen_class_73466_coordinates']:assert cid(f,x)==73466
        for e in proof['events']:
            if e[0]=='raw':
                _,f,x,v=e
                values.seek(N*f+x);assert values.read(1)==bytes([v]) and v in (1,2)
                goals.append((cid(f,x),v));continue
            token,f,x,u,v,d,s,a,b=e
            assert token=='join' and len({x,u,v})==3 and add(x,add(u,v))==s
            assert d in {rep(sub(x,u)),rep(sub(x,v)),rep(sub(u,v))}
            lit=family(d,s);assert lit in baseline|additional
            if lit not in baseline:sources.add(lit)
            assert goals[a]==(cid(f,x),1)
            assert goals[b][0]==cid(f,u)
            goals.append((cid(f,v),goals[b][1]))
        assert sources==additional
        justified=set()
        for f,x,v,r in proof['goals']:
            assert goals[r]==(cid(f,x),v)
            justified.add((f,x,v))
        eq=proof['plane_equality'];P,Q,k=eq['left'],eq['right'],eq['translation'];shared=eq['common']
        assert len(shared)==len(set(shared))==4
        assert all((P,x,1) in justified and (Q,sub(x,k),1) in justified for x in shared)
        x=eq['opposite_left_coordinate'];assert (P,x,1) in justified and (Q,sub(x,k),2) in justified
    right=None;left={}
    for mark,i,*ps in struct.iter_unpack('<BH26H',bank.read_bytes()):
        if mark not in (19,33):continue
        libs={family(d,s) for d,s in zip(ps[::2],ps[1::2])}
        if mark==19:left[i]=libs
        elif i==870:right=libs
    assert len(left)==515 and right is not None
    removed=sorted(i for i,libs in left.items() if additional<=libs|right)
    assert removed==[427,428]==proof['projection']['selected_support19_native_originals']
    print(json.dumps({'signed_join_count':sum(e[0]=='join' for e in proof['events']),'bare_signed_clause':sorted(sources),
                      'native_19_with_33_row_870':removed,'common':shared,'left_inside_right_outside':x},sort_keys=True))
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('work',type=Path);ap.add_argument('proof',type=Path);args=ap.parse_args()
    replay(args.work,json.loads(args.proof.read_text()))
