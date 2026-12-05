"""Measure exact per-cell clause storage under an independently reconstructed delta tree."""
import argparse,json,lzma,time
from pathlib import Path
from hashlib import sha256
p=argparse.ArgumentParser(description=__doc__);p.add_argument('cores',type=Path);p.add_argument('out',type=Path)
a=p.parse_args()
data=lzma.decompress(a.cores.read_bytes()).decode().splitlines()
rows=[tuple(map(int,line.split()[4:])) for line in data]
allids=sorted({x for row in rows for x in row});rank={r:i for i,r in enumerate(allids)}
sets=[sum(1<<rank[r] for r in row) for row in rows];n=len(sets)
sizes=[x.bit_count() for x in sets];best=sizes.copy();parents=[-1]*n
seen=[False]*n;ordered=[];begin=time.monotonic()
for _ in range(n):
    j=min((k for k in range(n) if not seen[k]),key=best.__getitem__)
    seen[j]=True; ordered.append(j);mask=sets[j]
    for q in range(n):
        if seen[q] or abs(sizes[q]-sizes[j])>=best[q]:continue
        c=(mask^sets[q]).bit_count()
        if c<best[q]:parents[q]=j;best[q]=c
def positions(w):
    while w:
        b=w&-w;yield b.bit_length()-1;w^=b
def varint(x):
    v=[]
    while x>=128:v.append((x%128)|128);x=x//128
    return bytes([*v,x])
def sums(ns):
    return [n-p for n,p in zip(ns,[-1]+ns)]
restored={};encoded=bytearray();gamma=0;rice=0;by_hard=[]
for i in ordered:
    pi=parents[i];old=restored.get(pi,0);delta=sets[i]^old
    inds=list(positions(delta));depth=0;x=i
    while parents[x]!=-1:depth+=1;x=parents[x]
    gaps=sums(inds); assert all(x>0 for x in gaps)
    gbits=sum(2*x.bit_length()-1 for x in gaps)
    rbits=min(sum(((d-1)>>k)+1+k for d in gaps)+4 for k in range(16))
    gamma+=gbits;rice+=rbits
    for x in [i,pi+1,len(inds),*gaps]:encoded.extend(varint(x))
    restored[i]=old^sum(1<<x for x in inds)
    assert restored[i]==sets[i]
    by_hard.append((i,pi,depth,len(inds),rbits))
summary=dict(scope='Exact XOR-delta representation for all 1899 geometric input clause sets; every set was reconstructed and compared.',cores_sha256=sha256(a.cores.read_bytes()).hexdigest(),total_cells=n,unique_clauses=len(allids),original_memberships=sum(sizes),total_delta_memberships=sum(best),roots=sum(p<0 for p in parents),max_depth=max(x[2] for x in by_hard),rice_payload_bits=rice,gamma_payload_bits=gamma,raw_varint_bytes=len(encoded),xz_varint_bytes=len(lzma.compress(encoded,preset=6)),seconds=round(time.monotonic()-begin,3))
a.out.write_text(json.dumps(summary,indent=2)+'\n');print(summary)
