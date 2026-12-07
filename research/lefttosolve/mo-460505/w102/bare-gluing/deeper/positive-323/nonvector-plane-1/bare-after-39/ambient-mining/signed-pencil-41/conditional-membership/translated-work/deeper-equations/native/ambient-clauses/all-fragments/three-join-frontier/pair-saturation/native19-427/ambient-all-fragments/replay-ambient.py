"""Independently verify signed marked-plane incidence certificates in original coordinates.

Run from any location as `python3 replay-ambient.py <certificate.json>`. The
working repository must contain the archived specimen under positive-323.
A shard declaring the four compulsory short directions is verified conditional
on that full signed list; its separate native-table implication is cited by
the search manifest.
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

def replay(record,base):
    start,end=record['first_marked_plane'],record['end_exclusive']
    assert 0<=start<end<=3481
    absolute=read(base/'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638235.json')
    mask=zlib.decompress(decode(absolute['bitmask_zlib_base64']))
    assert sha(mask)==absolute['bitmask_sha256']=='3f5aa35610193a3e6105955bfa90ce3986a68437234c9e44ec8ed13c6a6c3584'
    physical=bytearray()
    for block in (0,1150,2300,3450):
        a=read(base/f'short-domain/bare-physical-flags-{block}.json')
        b=zlib.decompress(decode(a['flags_zlib_base64']))
        assert a['plane_start']==block and sha(b)==a['sha256'];physical.extend(b)
    extra=read(base/'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json')
    assert sha(physical)==extra['baseline_sha256']
    for i in extra['new_exterior_indices']:
        assert physical[i]==0;physical[i]=2
    assert sha(physical)=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    original=root_table(read(base/'short-domain/direct-census.json')['sample_record']);signed=dict(original)
    root=record['root'];assumptions=[root] if isinstance(root,int) else root
    assert assumptions in ([246581],[246581,1651185,1701486,1987983,2114829])
    for h in assumptions:
        axis,total=divmod(h,N)
        for d in arms(axis,total):assert signed.setdefault(d,total)==total
    state=physical[start*N:end*N];depends=bytearray(len(state));events=decode(record['events_b64']);witnesses=decode(record['witnesses_b64'])
    assert sha(events)==record['events_sha256'] and sha(witnesses)==record['witnesses_sha256']
    ne=0
    for f,x,u,v,d,s,t in rows(events,7):
        assert start<=f<end and all(0<=i<N for i in (x,u,v)) and len({x,u,v})==3
        assert d in {rep(sub(x,u)),rep(sub(x,v)),rep(sub(u,v))} and signed[d]==add(x,add(u,v))==s
        o=(f-start)*N;assert state[o+x]==1 and state[o+u]==t and t in (1,2) and state[o+v]==0
        state[o+v]=t;depends[o+v]=bool(depends[o+x] or depends[o+u] or d not in original);ne+=1
    n=0;previous=0;count=0;keys=[]
    for delta,f,x,y,z,conditional in rows(witnesses,6):
        assert delta>0 and start<=f<end and all(0<=i<N for i in (x,y,z)) and len({x,y,z})==3
        h=previous+delta;previous=h;d=rep(sub(x,y));s=add(x,add(y,z))
        assert family(d,s)==h
        for a in arms(d,s):
            q=a*N+s;assert not mask[q//8]&(1<<(q%8)) and signed.get(a,s)==s
        o=(f-start)*N;assert state[o+x]==state[o+y]==1 and state[o+z]==2
        assert bool(depends[o+x] or depends[o+y] or depends[o+z])==conditional
        count+=conditional;keys.append(h);n+=1
    assert n==record['witnessed_families'] and ne==record['signed_events']
    assert count==record['statistics']['root_required_winners']
    print(json.dumps({'range':[start,end],'events':ne,'witnessed_families':n,'root_conditioned':count,'final_flags_sha256':sha(state)},sort_keys=True))
    return set(keys)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',nargs='+',type=Path)
    args=parser.parse_args()
    positive=next(p for p in Path(__file__).resolve().parents if p.name=='positive-323')
    union=set()
    for fn in args.certificate:
        packet=read(fn)
        for record in packet.get('shards',[packet]):union.update(replay(record,positive))
    print('unique signed families',len(union))
