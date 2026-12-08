"""Pack a fully verified Lucas data set as kernel-readable natural-number rows."""
import argparse,gzip,hashlib,json
from pathlib import Path
from math import prod

def var(n):
    assert n>=0
    out=bytearray()
    while n>=128:
        out.append(n%128+128);n//=128
    out.append(n);return out

def factor_stream(fs,ranks):
    b=var(len(fs))
    for q,e in fs:
        assert e>0
        b+=var(2*ranks[q]+(e>1))
        if e>1:b+=var(e)
    return b

def natural(b):
    return int.from_bytes(b,'little')

def take(z):
    n=0;step=1
    while True:
        z,b=divmod(z,256);n+=(b%128)*step
        if b<128:return n,z
        step*=128

def decode_factors(z,values):
    n,z=take(z);fs=[]
    for _ in range(n):
        t,z=take(z);index,extra=divmod(t,2)
        if extra:e,z=take(z)
        else:e=1
        fs.append([values[index],e])
    return fs,z

def pack(data):
    C={p:(a,fs) for p,a,fs in data['certificates']}
    P={p:(g,fs) for p,g,fs in data['plus']}
    useful={2}
    def need(p):
        if p in useful:return
        for q,e in C[p][1]:need(q)
        useful.add(p)
    for _,_,N in data['witnesses']:
        if N in P:
            for q,e in P[N][1]:need(q)
        else:need(N)
    ordered=sorted(useful);ranks={p:i for i,p in enumerate(ordered)}
    codes=[natural(var(2)+var(0)+var(0))]
    for p in ordered[1:]:
        a,fs=C[p];c=natural(var(p)+var(a)+factor_stream(fs,ranks));codes.append(c)
        pv,z=take(c);av,z=take(z);actual,end=decode_factors(z,ordered)
        assert pv==p and av==a and actual==fs and end==0
        assert all(ranks[q]<ranks[p] for q,e in fs)
    witnesses=[0,0]
    for n,k,N in sorted(data['witnesses']):
        assert len(witnesses)==n
        if N in P:
            (D,a,b),fs=P[N]
            v=(a+1)*pow(b,-1,N)%N
            assert 0<v<3000
            h=(v*v-D)%N;inv=pow(h,N-2,N)
            assert ((v*v+D)*inv%N,2*v*inv%N)==(a,b)
            z=natural(var(k)+var(0)+var(D)+var(v)+factor_stream(fs,ranks))
            kk,r=take(z);tag,r=take(r);DD,r=take(r);vv,r=take(r);ff,end=decode_factors(r,ordered)
            assert (kk,tag,DD,vv,ff,end)==(k,0,D,v,fs,0)
        else:
            z=natural(var(k)+var(1+ranks[N]))
            kk,r=take(z);tag,end=take(r);assert kk==k and ordered[tag-1]==N and end==0
        witnesses.append(z)
    return codes,witnesses

def lean_blocks(label,codes,block):
    lines=[]
    for i in range(0,len(codes),block):
        chunk=codes[i:i+block]
        lines.append(f'private def {label}Block{i//block} : Array Nat := #['+
                     ','.join(hex(x) for x in chunk)+']')
    lines+=['',f'private def {label}Block : Nat → Array Nat']
    for i in range((len(codes)+block-1)//block):lines.append(f'  | {i} => {label}Block{i}')
    lines+=['  | _ => #[]','',f'def {label}Code (i : Nat) : Nat :=',
            f'  ({label}Block (i / {block}))[i % {block}]?.getD 0','']
    return '\n'.join(lines)

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('source',type=Path);ap.add_argument('out',type=Path);a=ap.parse_args()
    packet=json.loads(gzip.decompress(a.source.read_bytes()));codes,w=pack(packet)
    txt='import Init\n\nnamespace PartitionPrimeData\n\n'+lean_blocks('ordinary',codes,64)+'\n'+lean_blocks('witness',w,32)
    txt+=f'\ndef ordinaryCount : Nat := {len(codes)}\n\nend PartitionPrimeData\n'
    a.out.write_text(txt)
    print('ordinary rows',len(codes),'witness indices',len(w)-2,'bytes',a.out.stat().st_size,'source sha',hashlib.sha256(a.out.read_bytes()).hexdigest())
if __name__=='__main__':main()
