"""Emit bounded kernel checks and a balanced interval proof from an actual CRT origin."""
import argparse
from hashlib import sha256
import json
from pathlib import Path


def emit(certificate, destination, cap):
    x=certificate['cutoff']
    N=certificate['sites'] if cap is None else min(certificate['sites'],cap)
    A=int(certificate['origin_hex'],16)
    prime=bytearray(b'\x01')*(x+1)
    prime[:2]=b'\x00\x00'
    for p in range(2,x+1):
        if prime[p] and p*p<=x:
            prime[p*p::p]=bytes((x-p*p)//p+1)
    witnesses=[0]*N
    for p in range(x,1,-1):
        if prime[p] and p%5 in (2,3):
            for j in range((-A)%p,N,p):
                witnesses[j]=p
    assert all(p and (A+j)%p==0 for j,p in enumerate(witnesses))
    if N==certificate['sites']:
        assert sha256(b''.join(p.to_bytes(4,'little') for p in witnesses)).hexdigest()==certificate['witness_le32_sha256']
    out=['import TranslatedCover','', 'namespace W388ConcreteTranslated', 'open W388TranslatedCover',
         'set_option maxRecDepth 10000', '', 'def origin : Nat := '+hex(A), '']
    chunks=[]
    for start in range(0,N,128):
        ws=witnesses[start:start+128]
        key=f'chunk_{start}'
        out.append(f'private def w_{start} : List Nat := ['+','.join(map(str,ws))+']')
        out.append(f'private theorem {key} : Interval {x} (origin+{start}) {len(ws)} :=')
        out.append(f'  sound {x} (origin+{start}) w_{start} (by rfl)')
        out.append('')
        chunks.append((start,len(ws),key))
    depth=0
    while len(chunks)>1:
        merged=[]
        for i in range(0,len(chunks),2):
            if i+1==len(chunks):
                merged.append(chunks[i]);continue
            lo,n,ln=chunks[i];hi,m,rn=chunks[i+1]
            assert lo+n==hi
            key=f'segment_{depth}_{lo}'
            out.append(f'private theorem {key} : Interval {x} (origin+{lo}) {n+m} :=')
            out.append(f'  append (m:={n}) (n:={m}) {ln} {rn}')
            out.append('')
            merged.append((lo,n+m,key))
        chunks=merged
        depth+=1
    lo,n,key=chunks[0]
    assert lo==0 and n==N
    out.append(f'theorem translated_cover : ∀ j < {N}, Hit {x} (origin+j) := {key}')
    out.append('#print axioms translated_cover')
    out.append('end W388ConcreteTranslated')
    destination.write_text('\n'.join(out)+'\n')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificate',type=Path)
    p.add_argument('destination',type=Path)
    p.add_argument('--smoke',type=int)
    args=p.parse_args()
    emit(json.loads(args.certificate.read_text()),args.destination,args.smoke)

