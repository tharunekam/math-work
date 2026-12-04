"""Reindex the two finite searches in Python, including the join transposed by right source."""
import sys
from pathlib import Path
import numpy as np

base=Path(sys.argv[1])
stream=base.with_suffix('.bin').open('rb')
def take(type_,n):
    v=np.fromfile(stream,dtype=type_,count=int(n))
    assert len(v)==n
    return v
def u32(n=1):
    return tuple(map(int,take('=u4',n)))
def unpack(index):
    values=[]
    for _ in range(4):
        index,r=divmod(index,2*H+1)
        values.append(r-H)
    assert index==0
    return tuple(reversed(values))
expected={tuple(map(int,row.split())) for row in base.with_suffix('.survivors').read_text().splitlines()}
found=set()
if base.name.startswith('triangle'):
    H,size,np_=u32(3)
    assert size==(2*H+1)**4
    masks_src=Path(__file__).with_name("ordinary_masks.hex").read_text().splitlines()
    exact={int(s.split()[0]):s.split() for s in masks_src}
    assert len(exact)==np_
    checks=0
    primes=[]
    for _ in range(np_):
        p,ni,nj=u32(3)
        I,J=take('=u2',size),take('=u2',size)
        admit=take('u1',ni*nj).reshape(ni,nj)
        meta=exact[p]
        assert list(map(int,meta[1:4]))==[ni,nj,int(admit.sum())]
        bits=meta[5].split(",")
        assert len(bits)==ni and all(int("".join(map(str,row)),2)==int(bit,16) for row,bit in zip(admit,bits))
        checks+=ni*nj
        masks=[]
        for j in range(nj):
            valid=admit[I,j]
            valid[size//2]=0
            masks.append(int.from_bytes(np.packbits(valid,bitorder='little').tobytes(),'little'))
        primes.append((J.tolist(),masks))
    zero,other=primes[0],primes[1:]
    for j in range(size):
        if j==size//2:
            continue
        survivors=zero[1][zero[0][j]]
        for ids,masks in other:
            survivors &= masks[ids[j]]
            if not survivors:
                break
        while survivors:
            bit=survivors & -survivors
            i=bit.bit_length()-1
            survivors ^= bit
            found.add(unpack(i)+unpack(j))
    print("independently matched every admission mask,",checks,"ordinary local ratio pairs at",np_,"primes")
    tested=(size-1)**2
else:
    D,H,nq,np_=u32(4)
    block=(2*H+1)**2
    primes=[]
    for _ in range(np_):
        p,n,nt=u32(3)
        qid=take('=u2',nq)
        left,right=take('=u2',block),take('=u2',block)
        sums=take('=u2',n*n).reshape(n,n)
        admit=take('u1',nt*n).reshape(nt,n)
        profile=sums[left[:,None],right].ravel()
        primes.append((qid,profile,admit))
    for q in range(nq):
        ss=np.arange(block**2)
        for ids,profile,admit in primes:
            ss=ss[admit[ids[q],profile[ss]].astype(bool)]
        for j in ss:
            found.add((q,)+unpack(int(j)))
    tested=nq*block**2
assert stream.read()==b'' and found==expected
print(base.name,'independently joined',tested,'profiles, exact survivors',sorted(found))
