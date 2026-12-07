"""Replay individual positive-join/class-transfer obstructions on fixed native donor 7#1352."""
import argparse
import hashlib
import json
import mmap
import struct
from collections import Counter
from functools import lru_cache
from pathlib import Path

N=2187
def require(ok,reason):
    if not ok: raise ValueError(reason)

@lru_cache(maxsize=120000)
def addition(a,b):
    val=0
    for k in range(7):
        a,x=divmod(a,3); b,y=divmod(b,3); val+=(x+y)%3*3**k
    return val

def opposite(a): return addition(a,a)
def direction(x,y):
    d=addition(x,opposite(y))
    return min(d,opposite(d))

def main():
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('data',type=Path);args.add_argument('requested',type=Path)
    args.add_argument('results',type=Path);args.add_argument('receipt',type=Path)
    p=args.parse_args()
    raw=p.results.read_bytes(); vals=[json.loads(b) for b in raw.splitlines()]
    wanted=[tuple(map(int,x.split())) for x in p.requested.read_text().splitlines()]
    require(wanted==[(r['mark'],r['id']) for r in vals] and len(set(wanted))==len(wanted),'exact frozen signed cases')
    require((7,1352) not in wanted,'non-vacuous extra host')
    def pinned(name,sha):
        s=(p.data/name).read_bytes()
        require(hashlib.sha256(s).hexdigest()==sha,name)
        return s
    physical=pinned('physical.u8','c3933c886b5a531fe7137cf8297b48a8df62116bb9cd65d4decfd1118bb4c45d')
    classes=pinned('classes.u32','00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981')
    rows=pinned('rows.bin','1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5')
    signs=pinned('bare.txt','797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635')
    needed=set(wanted)|{(7,1352)}
    bank={}
    for s,i,*r in struct.iter_unpack('<BH26H',rows):
        if (s,i) in needed: bank[s,i]=dict(zip(r[::2],r[1::2]))
    require(set(bank)==needed,'complete native physical tables')
    fixed=dict(tuple(map(int,x.split())) for x in signs.splitlines())
    fixed.update(bank[7,1352])
    kinds=Counter();closed=[];steps=transfers=0
    for row in vals:
        pair=row['mark'],row['id']
        if row.get('status')=='saturated':
            continue
        assignment=dict(fixed)
        for d,t in bank[pair].items():
            require(assignment.get(d,t)==t,'compatible signs')
            assignment[d]=t
        known=set()
        for x,y,z,w in row['steps']:
            for i in (x,y,z,w):require(0<=i<len(physical),'physical index')
            require(x!=y and x//N==y//N==z//N,'common marked plane')
            require(all(physical[i]==1 or i in known for i in (x,y)),'premature joined points')
            d=direction(x%N,y%N)
            require(d in assignment,'missing signed total')
            require(addition(addition(x%N,y%N),z%N)==assignment[d],'signed point sum')
            require(classes[4*z:4*z+4]==classes[4*w:4*w+4],'different incidence classes')
            known.add(w);steps+=1;transfers+=int(w!=z)
        endpoints=row['physical_ids']
        require(all(physical[i]==1 or i in known for i in endpoints),'unproved terminal')
        if row['terminal']=='exterior': require(len(endpoints)==1 and physical[endpoints[0]]==2,'original exterior')
        elif row['terminal']=='capacity':
            require(len(endpoints)==len(set(endpoints))==28 and len({i//N for i in endpoints})==1,'28 distinct coplanar')
        else: raise ValueError('unknown terminal')
        kinds[row['terminal']]+=1;closed.append(list(pair))
    receipt={'specimen':323,'condition':'7:1352','requested':len(wanted),'closed':closed,'kinds':dict(kinds),'joins':steps,'nonidentity_class_transfers':transfers,'raw_sha256':hashlib.sha256(raw).hexdigest(),'requests_sha256':hashlib.sha256(p.requested.read_bytes()).hexdigest()}
    p.receipt.write_text(json.dumps(receipt,sort_keys=True)+'\n')
    print(json.dumps({**receipt,'closed':len(closed)},sort_keys=True))

if __name__=='__main__':
    main()
