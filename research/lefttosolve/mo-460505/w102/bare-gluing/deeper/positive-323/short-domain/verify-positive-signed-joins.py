"""Replay signed joins at certified points in arbitrary F3^7 plane ledgers."""
from argparse import ArgumentParser
from array import array
from hashlib import sha256
from pathlib import Path
import json
import struct

N,F=2187,3481
def need(p,m):
    if not p:raise ValueError(m)
def plus(a,b):
    out,u=0,1
    for _ in range(7):
        out+=u*((a%3+b%3)%3)
        a,b,u=a//3,b//3,u*3
    return out
def root(parent,c):
    while c in parent:
        r=parent[c]
        if r in parent:parent[c]=parent[r]
        c=r
    return c
def sha(path):
    with path.open('rb') as f:
        import hashlib
        return hashlib.file_digest(f,'sha256').hexdigest()
def run(w):
    prior=w/'conditional-groups.bin'
    with prior.open('rb') as f:
        K=array('I');K.fromfile(f,N*F)
    if __import__('sys').byteorder!='little':K.byteswap()
    flags=(w/'model-projected-flags.bin').read_bytes()
    need(len(flags)==N*F,'physical size')
    state=bytearray(N*F);parent={}
    for i,v in enumerate(flags):
        if v:state[K[i]]|=v
    need(3 not in state,'baseline consistent')
    with (w/'geometry.bin').open('rb') as f:D=list(struct.unpack('<2187h',f.read(N*2)))
    for row in (w/'model.tsv').read_text().splitlines():
        d,t=map(int,row.split());D[d]=D[plus(d,d)]=t
    # Each stored operation follows the iff induced by a known line through a known member.
    clash=False;count=0
    for row in (w/'positive-join-merges.tsv').read_text().splitlines():
        need(not clash,'extra rows after clash')
        f,x,d,y,z=map(int,row.split());count+=1
        need(f!=2 and 0<=f<F and all(0<=p<N for p in (x,y,z,d)),'valid original frame')
        need(y==plus(x,d) and D[d]>=0 and plus(x,plus(y,z))==D[d] and len({x,y,z})==3,'exact original-coordinate line')
        need(state[root(parent,K[N*f+x])]==1,'line entirely in the plane if either other point is in it')
        a,b=sorted([root(parent,K[N*f+y]),root(parent,K[N*f+z])])
        need(a!=b,'effective merge')
        clash=state[a]|state[b]==3
        if not clash:
            parent[b]=a;state[a]|=state[b]
    rec=json.loads((w/'positive-join-result.json').read_bytes())
    need(rec['merges']==count,'total joins')
    if clash:
        need(rec['result']=='incompatible','conclusive root conflict')
    else:
        need(rec['result']=='consistent','conclusion')
        st=sha256();gh=sha256();pc=nc=0
        for start in range(0,len(K),2187):
            original=K[start:start+N]
            group=array('I',[root(parent,q) for q in original])
            values=bytes(N) if start//N==2 else bytes(state[q] for q in group)
            pc+=values.count(1);nc+=values.count(2)
            if __import__('sys').byteorder!='little':group.byteswap()
            gh.update(group);st.update(values)
        need(st.hexdigest()==sha(w/'joined-flags.bin') and gh.hexdigest()==sha(w/'joined-groups.bin'),'every physical value and class')
        need((pc,nc)==(rec['positives'],rec['exteriors']),'positive and exterior cardinalities')
    print(json.dumps({'joins_verified':count,'contradiction':clash,'ledger':sha(w/'model-projected-flags.bin'),'result':rec}),flush=True)

if __name__=='__main__':
    p=ArgumentParser(description=__doc__);p.add_argument('directories',type=Path,nargs='+')
    for d in p.parse_args().directories:run(d)
