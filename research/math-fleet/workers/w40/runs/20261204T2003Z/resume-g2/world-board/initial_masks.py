"""Estimate lossless interval encoding for the exact signed-literal starting masks of all 17,329 worlds."""
from pathlib import Path
import argparse,json,hashlib,lzma
from collections import Counter
p=argparse.ArgumentParser(description=__doc__);p.add_argument('assumptions',type=Path);p.add_argument('trees',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
v=[0]*2080;worlds=0
def idx(x):return 2*(abs(x)-1)+int(x>0)
def parse(it):
    x=next(it)
    if not x:return None,1
    l,n=parse(it);r,m=parse(it);return (idx(x),l,n,r,m),n+m
def plant(t,i):
    if t is None:return
    x,l,n,r,m=t
    v[x]|=((1<<n)-1)<<i;v[x^1]|=((1<<m)-1)<<(i+n)
    plant(l,i);plant(r,i+n)
for s,tree in zip(a.assumptions.read_text().splitlines(),a.trees.read_text().splitlines(),strict=True):
    t,count=parse(iter(map(int,tree.split()[4:])))
    for lit in s.split()[2:]:v[idx(int(lit))]|=((1<<count)-1)<<worlds
    plant(t,worlds);worlds+=count
assert worlds==17329
def gamma(x):
    n=x+1;k=n.bit_length()-1
    return (1|(n^(1<<k))<<1)<<k,2*k+1
def rice(x,b):
    q=x>>b
    return ((1|((x%(1<<b))<<1))<<q,q+1+b)
def bits(n):
    start=0;records=[]
    while n:
        delta=(n&-n).bit_length()-1;n>>=delta;length=((n^(n+1)).bit_length()-1)
        records.append((delta,length-1));n>>=length
    return records
lengths=Counter();packed=[];nruns=0
for board in v:
    rs=bits(board);nruns+=len(rs)
    codes=[None]+list(range(11))
    def emit(x,k):return gamma(x) if k is None else rice(x,k)
    ga=min(codes,key=lambda k:sum(emit(g,k)[1] for g,n in rs))
    la=min(codes,key=lambda k:sum(emit(n,k)[1] for g,n in rs))
    w=1
    for g,n in reversed(rs):
        for x,k in [(n,la),(g,ga)]:
            b,l=emit(x,k);w=(w<<l)|b
    gk=0 if ga is None else ga+1;lk=0 if la is None else la+1
    if rs:packed.append((w<<8)|(lk<<4)|gk)
    else:packed.append(0)
    lengths['set_bits']+=board.bit_count();lengths['encoded_bits']+=w.bit_length()+8 if rs else 0
data='\n'.join(map(hex,packed)).encode();raw='\n'.join(map(hex,v)).encode()
a.out.mkdir(exist_ok=True,parents=True);(a.out/'seeds.txt.xz').write_bytes(lzma.compress(data))
(a.out/'raw.txt.xz').write_bytes(lzma.compress(raw))
record={'worlds':worlds,'columns':len(v),'nonempty_columns':sum(bool(x) for x in v),'runs':nruns,'set_bits':lengths['set_bits'],'encoded_bits':lengths['encoded_bits'],'text_bytes':len(data),'raw_hex_bytes':len(raw),'raw_sha256':hashlib.sha256(raw).hexdigest(),'compressed_source_sha256':hashlib.sha256(data).hexdigest()}
(a.out/'summary.json').write_text(json.dumps(record,indent=2)+'\n');print(record)
