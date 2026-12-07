"""Recover every subgroup symmetry induced by a permutation of the five maxima."""
import itertools
import json
import sys
from pathlib import Path
import numpy as np
from collections import Counter

def rref(A):
    R=A.copy()%3; piv=[]
    for i in range(R.shape[1]):
        k=len(piv)
        if k==R.shape[0]: break
        indices=np.flatnonzero(R[k:,i])
        if len(indices)==0:continue
        j=k+indices[0];R[[j,k]]=R[[k,j]]
        R[k]=R[k]*R[k,i]%3
        for t in range(R.shape[0]):
            if t!=k:R[t]=(R[t]-R[t,i]*R[k])%3
        piv.append(i)
    return piv,R

def inv(A):
    p,B=rref(np.hstack([A,np.eye(7,dtype=np.int16)]))
    assert p[:7]==list(range(7))
    return B[:,7:]
pw=3**np.arange(7,dtype=np.int16)
def unpack(seq):return (np.array(seq,dtype=np.int16)[None,:]//pw[:,None])%3
def pack(M):
    x=M%3
    return np.minimum(pw@x,pw@(-x%3))
def list_groups(core,blocks):
    H,L=core[:5],core[5:13]
    E=[set(b[:2]) for b in blocks];shapes=[frozenset(i for i,b in enumerate(blocks) if x in b) for x in L]
    assert len(set(shapes))==8 and len(set(tuple(sorted(e)) for e in E))==10
    for highs in itertools.permutations(range(5)):
        t={a:H[h] for a,h in zip(H,highs)}
        ep=[E.index({t[x] for x in e}) for e in E]
        image=[frozenset(ep[j] for j in s) for s in shapes]
        if set(image)!=set(shapes):continue
        yield list(highs)+[5+shapes.index(s) for s in image]

def compute(c,blocks,optional,pivots):
    M=unpack(c); piv=rref(M[:,:13])[0]; assert len(piv)==7
    inverse=inv(M[:,piv])
    S=unpack(pivots);valid=[]
    for perm in list_groups(c,blocks):
        target=np.array([c[j] for j in perm]);Y=unpack(target)
        for sig in itertools.product([1,2],repeat=6):
            T=((Y[:,piv]*np.array([1,*sig],dtype=np.int16))@inverse)%3
            q=pack(T@M)
            if not np.array_equal(q[:13],target):continue
            if sorted(q[13:17])!=sorted(c[13:17]) or sorted(q[17:])!=sorted(c[17:]):continue
            table=dict(zip(c,q))
            if {tuple(sorted(table[x] for x in b)) for b in blocks}!={tuple(sorted(b)) for b in blocks}:continue
            assert sorted(pack(T@unpack(optional)))==sorted(optional)
            p=pack(T@S);assert sorted(p)==sorted(pivots)
            valid.append((T,p))
    remaining=set(map(int,pivots));orb=[]
    while remaining:
        a=min(remaining);i=pivots.index(a);images=sorted(set(int(p[i]) for _,p in valid))
        assert len(set(images)&remaining)==len(images);remaining.difference_update(images);orb.append(images)
    return {'group_order':len(valid),'matrices':[T.tolist() for T,_ in valid],'orbits':orb}

data=list(map(int,Path(sys.argv[1]).read_text().split())); it=iter(data); p=json.load(open(sys.argv[2]))
out=[]
for j in range(22):
    i,n=next(it),next(it);assert i==j
    c=[next(it) for _ in range(20)];b=[[next(it) for _ in range(4)] for _ in range(10)]
    x=[next(it) for _ in range(n)]
    v=compute(c,b,x,p[j]['qualifying_pivots']);out.append(v)
    print(i,v['group_order'],len(v['orbits']),flush=True)
assert list(it)==[]
Path(sys.argv[3]).write_text(json.dumps(out,separators=(',',':'))+'\n')
