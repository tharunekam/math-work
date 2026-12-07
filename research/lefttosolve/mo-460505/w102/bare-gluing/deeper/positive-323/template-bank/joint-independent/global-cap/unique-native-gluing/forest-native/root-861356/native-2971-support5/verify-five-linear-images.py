"""Check the five ternary translated-plane obstructions in physical coordinates."""
import base64
import hashlib
import json
import sys
import zlib
from pathlib import Path

N=2187
def add(x,y,sign=1):
    value=0
    power=1
    for _ in range(7):
        value += power*((x%3 + sign*(y%3))%3)
        power*=3
        x//=3
        y//=3
    return value
def axis(x,y):
    u=add(x,y,-1)
    return min(u,add(0,u,-1))
def key(x,y,z):
    return min(axis(x,y),axis(y,z),axis(x,z))*N+add(add(x,y),z)
def arms(k):
    d,t=divmod(k,N)
    return [axis(0,u) for u in [d,add(d,t),add(d,t,-1)]]
def original():
    rows='010000 000010 211222 001000 100000 011111 000000 000100 000001'.split()
    phases=[2,2,0,2,0,1,0,0,1]
    triples='018 238 458 678 027 147 367 587 034 154 274 684 046 136 286 576 053 123 463 783 065 185 245 375 071 261 351 481 082 172 342 562 160 250 380 470'.split()
    signs={1:0}
    for m in triples:
        p=[3*int(rows[i],3)+(phases[i]+int(j==2))%3 for j,i in enumerate(map(int,m))]
        t=add(add(p[0],p[1]),p[2])
        for j in range(3):
            d=axis(p[j],p[(j+1)%3]);assert d not in signs
            signs[d]=t
    assert len(signs)==109
    return signs

def force(rec,signs):
    s=set(rec['seed']);assert len(s)==len(rec['seed'])
    for x,y,d,t,z in rec['trace']:
        assert x in s and y in s and x!=y and z not in s
        assert d==axis(x,y) and signs[d]==t==add(add(x,y),z)
        s.add(z)
    assert s==set(rec['points'])
    return s

raw=Path(sys.argv[1]).read_bytes()
packet=json.loads(raw)
snapshot=json.loads(Path(sys.argv[2]).read_bytes())
negative=zlib.decompress(base64.b64decode(snapshot['bitmask_zlib_base64']))
assert hashlib.sha256(negative).hexdigest()=='004de36ed56fe5865e040ab22c7943e057953f5eade71551fb2a43e8cf26af83'
rules=original();count=0
for c in packet['cases']:
    k=c['forbidden'];t=k%N;alt=dict(rules)
    for d in arms(k):
        assert alt.get(d,t)==t
        assert not (negative[(N*d+t)//8]>>(N*d+t)%8)&1
        alt[d]=t
    A=force(c['marked_A'],alt);B=force(c['marked_B'],alt)
    H=force(c['capacity_if_equal'],rules)
    assert len(H)==28 and 0 in A
    s=c['translation'];assert set(c['capacity_if_equal']['seed'])==set(c['marked_B']['seed'])|{s}
    common=c['shared'];assert len({y for x,y in common})==3
    for x,y in common:assert x in A and y in B and add(x,s)==y
    q=key(*(y for x,y in common));assert q==c['previously_forbidden']
    assert all((negative[(N*d+q%N)//8]>>((N*d+q%N)%8))&1 for d in arms(q))
    count+=sum(len(c[a]['trace']) for a in ['marked_A','marked_B','capacity_if_equal'])
assert len(packet['cases'])==5
print(json.dumps({'status':'passed','bare_new_families':5,'actual_signed_joins':count,'exterior_capacity_terminals':5,'forced_previously_forbidden_lines':5,'source_sha256':hashlib.sha256(raw).hexdigest()},sort_keys=True))
