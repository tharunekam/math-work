"""Check both the geometric implication and its novelty relative to the first signed closure."""
from array import array
from hashlib import sha256
from pathlib import Path
import json
import struct
import sys

N=2187
def plus(x,y):
    digits=[]
    for _ in range(7):
        digits.append((x%3+y%3)%3);x//=3;y//=3
    n=0
    for v in reversed(digits):n=3*n+v
    return n
def neg(x):return plus(x,x)
def axis(x,y):
    u=plus(x,neg(y));return min(u,neg(u))
def main():
    w=Path(sys.argv[1]);cases=json.loads(Path(sys.argv[2]).read_text())
    fl=(w/'physical-6118.bin').read_bytes();raw=(w/'export.groups').read_bytes()
    keys=array('I');keys.frombytes(raw)
    if sys.byteorder!='little':keys.byteswap()
    assert len(fl)==len(keys)==3481*N
    baseline=bytearray(len(fl))
    for k,v in zip(keys,fl):
        if v:baseline[k]|=v
    signed0=dict(tuple(map(int,s.split())) for s in (w/'native-initial.txt').read_text().splitlines())
    for r in cases:
        assert sha256(fl).hexdigest()==r['source_flags'] and sha256(raw).hexdigest()==r['source_classes']
        d,t=r['assumption'];assert d==41
        signed=dict(signed0);z=plus(t,neg(d))
        for a in [d,axis(d,z),axis(z,0)]:assert signed.setdefault(a,t)==t
        def replay(edges,full=False):
            parent,added={},{}
            def root(k):
                u=k
                while u in parent:u=parent[u]
                while k!=u:
                    v=parent[k];parent[k]=u;k=v
                return u
            def flag(k):
                k=root(keys[k]);return added.get(k,baseline[k])
            for f,x,y,z,dir,total in edges:
                if not full:
                    assert flag(f*N+x)==1 and len({x,y,z})==3
                    assert signed[axis(x,y)]==signed[axis(x,z)]==total and axis(x,y)==dir and plus(x,plus(y,z))==total
                a,b=root(keys[f*N+y]),root(keys[f*N+z])
                if a!=b:
                    val=added.get(a,baseline[a])|added.get(b,baseline[b])
                    assert val!=3
                    parent[b]=a;added[a]=val
            return flag
        f,g,s=r['left'],r['right'],r['translation'];assert 0<=f<3481 and 0<=g<3481 and 0<=s<N
        flag=replay(r['steps'])
        points=r['shared'];assert len(set(points))==len(points)==3
        for x in points:
            assert flag(f*N+x)==1 and flag(g*N+plus(x,neg(s)))==1
        d,actual,wrong=r['noncollinear_signed']
        a,b,c=points
        assert axis(a,b)==d and signed0[d]==actual and plus(a,plus(b,c))==wrong and actual!=wrong
        (source,v),(target,v2)=r['known_cell'],r['consequence'];assert v==v2 and v in (1,2) and flag(source)==v
        a,x=divmod(source,N);b,y=divmod(target,N)
        assert (a==f and b==g and plus(y,s)==x) or (a==g and b==f and plus(x,s)==y)
        full_forest=(w/f'trace-{t}.bin').read_bytes()
        previous=replay(struct.iter_unpack('<6H',full_forest),True)
        assert previous(source)==v and previous(target)==0
        print(t,f,g,s,'joins',len(r['steps']),'old',previous(target),'new',v,'cell',divmod(target,N),'forest',sha256(full_forest).hexdigest())
if __name__=='__main__':main()
