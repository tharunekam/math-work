"""Check two excluded unique double hosts and a third host's required short line."""
import argparse
import hashlib
import json
from pathlib import Path
from functools import lru_cache

N=2187
@lru_cache(None)
def add(a,b):
    if a==0 and b==0:return 0
    return (a+b)%3 + 3*add(a//3,b//3)

def neg(x):return add(x,x)
def sub(x,y):return add(x,neg(y))
def rep(x):return min(x,neg(x))

def line(physical, fields):
    f,x,h,y,z,a,b,s=fields
    source=[x,add(x,a),add(x,b)]
    moved=[y,add(y,a),add(y,b)]
    shift=sub(y,x)
    assert len(set(source))==3 and [add(u,shift) for u in source]==moved
    assert all(physical[f*N+u]==1 for u in [*source,z])
    assert all(physical[h*N+u]==1 for u in moved)
    assert physical[h*N+add(z,shift)]==2
    assert add(source[0],add(source[1],source[2]))==s
    axes=set(rep(sub(u,v)) for u in moved for v in moved if u!=v)
    return axes,s

def main():
    p=argparse.ArgumentParser();p.add_argument('inputs',type=Path);p.add_argument('nine',type=Path);p.add_argument('certificate',type=Path)
    a=p.parse_args();nine={r['total']:r for r in json.loads(a.nine.read_text())}
    result=json.loads(a.certificate.read_text())
    assert sorted(map(int,result))==[341,670,911,1249,1572,1777,1820]
    used=[]
    for t in [911,1249,1777]:
        flags=(a.inputs/f'result-{t}.bin').read_bytes()
        assert hashlib.sha256(flags).hexdigest()==nine[t]['flags_sha256']
        raw=result[str(t)][0].split();kind=raw[0];fields=list(map(int,raw[1:]))
        if t==911:
            assert kind=='forced';d,*entry=fields
            axes,s=line(flags,entry);assert axes=={d}=={1271} and s==0
            used.append([t,'short',d]);continue
        assert kind=='three';d,f,x,y,z,*entry=fields
        axes,s=line(flags,entry)
        assert len(axes)==3 and d in axes
        assert x!=y and rep(sub(x,y))==d
        assert flags[f*N+x]==flags[f*N+y]==1 and flags[f*N+z]==2
        assert z==sub(s,add(x,y))
        used.append([t,'contradiction',d,s])
    print(used)

if __name__=='__main__':main()
