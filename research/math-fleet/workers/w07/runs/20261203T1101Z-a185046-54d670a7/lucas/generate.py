from pathlib import Path
from math import prod, isqrt
from hashlib import sha256
import argparse

ap=argparse.ArgumentParser();ap.add_argument("--pilot",type=int);args=ap.parse_args()
base=Path(__file__).resolve().parent
src=base.parents[1]/"next-scout-1032"/"a185-feasibility"
raw=bytes.fromhex((src/"tail-source.hex").read_text())
assert sha256(raw).hexdigest()=="4fe556fe4892170b5229cf534b1af926fe7dbef5196160f80086f33d5627b7d2"
assert raw==(src/"tail-lucas-rows.bin").read_bytes()+(src/"tail-exceptions.bin").read_bytes()
def uint(z):
    n=0;s=0
    while True:
        b=next(z);n |= (b&127)<<s
        if b<128:return n
        s+=7
q=[p for p in range(2,1001) if all(p%d for d in range(2,isqrt(p)+1))]
rows=[0]*len(q); data=iter(raw[:78592]); old=[]
for _ in range(7397):
    b=uint(data); f=uint(data); factors=[(uint(data),uint(data)) for j in range(f)]
    p=1+prod(q[j]**e for j,e in factors); assert b<256 and f<16
    v=0
    for j,e in reversed(factors):
        assert j<8192 and 1<=e<=32
        # One-byte entries for small indices and short exponents; others take 2 or 3 bytes.
        # The low byte has an exponent flag, 6 index bits and an index continuation flag.
        if e!=1:v=(v<<8)|e
        if j>=64:v=(v<<8)|(j>>6)
        v=(v<<8)|((j&63)<<2)|(int(j>=64)<<1)|int(e!=1)
    rows.append((v<<12)|(f<<8)|b);q.append(p);old.append((b,factors))
assert list(data)==[]
exc=[]; data=iter(raw[78592:]);i=0
for _ in range(3192):
    i+=uint(data);p=uint(data);j=uint(data);assert 2*i+1+2*q[j]==p**3
    exc.append((i,p,j))
assert list(data)==[]
# Re-decode every new packed row and check it matches the independently produced certificate.
for row,(b,factors) in zip(rows[168:],old):
    assert b==row%256 and len(factors)==(row>>8)%16
    z=row>>12
    for j,e in factors:
        h=z%256;z>>=8
        t=h>>2
        if h&2:t+=(z%256)<<6;z>>=8
        g=1
        if h&1:g=z%256;z>>=8
        assert (t,g)==(j,e)
    assert z==0

def dispatch(name,typ,leaves):
    def rec(a,b):
        if b-a==1:return leaves[a]
        m=(a+b)//2
        return "(if k < %d then %s else %s)"%(m,rec(a,m),rec(m,b))
    return f"private def {name} (k : Nat) : {typ} :=\n  {rec(0,len(leaves))}\n\n"
def groups(x,n):return [x[k:k+n] for k in range(0,len(x),n)]
def pack(xs,w):return sum(x << (i*w) for i,x in enumerate(xs))
def hx(x):return hex(x) if x else "0"
chunk=32
qs=groups(q,chunk); rs=groups(rows,chunk)
qdata=dispatch("primeWords","Nat",[hx(pack(g,40)) for g in qs]);qdata+="private def value (i : Nat) : Nat := (primeWords (i / 32) >>> (40 * (i % 32))) % 1099511627776\n\n"
rdata=dispatch("rowWords","List Nat",["["+",".join(hx(x) for x in g)+"]" for g in rs]);rdata+="private def row (i : Nat) : Nat := (rowWords (i / 32))[i % 32]?.getD 0\n\n"
exs=[[] for _ in range(39)]
for i,p,j in exc:exs[i//65536].append((i%65536)+(p<<16)+(j<<30))
exdata=dispatch("exceptionWords","List Nat",["["+",".join(hx(x) for x in g)+"]" for g in exs]);
(base/"Values.part").write_text(qdata);(base/"Rows.part").write_text(rdata);(base/"Exceptions.part").write_text(exdata)
print(len(qdata),len(rdata),len(exdata),len(q),len(exc),max(map(len,exs)))
