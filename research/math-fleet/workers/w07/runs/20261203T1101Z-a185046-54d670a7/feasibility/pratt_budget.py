"""Measure compact Lucas certificate size for the sparse tail only."""
from pathlib import Path
from functools import cache
from hashlib import sha256
import sympy as sp
import json,time
p=Path(__file__).resolve().parent
tail=[tuple(map(int,r.split())) for r in (p/'sparse-tail.tsv').read_text().splitlines()[1:]]
def varint(n):
    out=bytearray()
    while n>=128:out.append(128+(n%128));n//=128
    out.append(n);return out
@cache
def cert(q):
    factors=sp.factorint(q-1)
    val=1
    for r,e in factors.items():val*=int(r)**int(e)
    assert val+1==q
    base=2
    while pow(base,q-1,q)!=1 or any(pow(base,(q-1)//int(r),q)==1 for r in factors):base+=1
    return base, {int(r):int(e) for r,e in factors.items()}
def estimate(cut):
    start=time.monotonic();data=[v for v in tail if v[1]>cut];pr=set()
    def visit(q):
        if q<=1000 or q in pr:return
        pr.add(q)
        for r in cert(q)[1]:visit(r)
    for m,z,q in data:visit(q)
    small=list(map(int,sp.primerange(2,1001)))
    rows=sorted(pr);idx={x:i for i,x in enumerate(small+rows)}
    package=bytearray()
    for q in rows:
        b,f=cert(q);package+=varint(b)+varint(len(f))
        for r,e in sorted(f.items()):
            package+=varint(idx[r])+varint(e)
    ex=bytearray();last=0
    for m,z,q in data:
        ex+=varint((m-last)//2)+varint(z)+varint(idx[q]);last=m
    if cut==1501:
        (p/'tail-lucas-rows.bin').write_bytes(package)
        (p/'tail-exceptions.bin').write_bytes(ex)
        (p/'tail-source.hex').write_text(package.hex()+ex.hex()+'\n')
    return dict(cutoff=cut,witness_count=len(data),unique_nodes=len(rows),factor_links=sum(len(cert(q)[1]) for q in rows),
                lucas_rows_bytes=len(package),exception_witness_bytes=len(ex),hex_source_bytes=2*(len(package)+len(ex)),
                raw_sha256=sha256(package+ex).hexdigest(),seconds=round(time.monotonic()-start,3))
res=[estimate(c) for c in (2003,1501,1409,1301,1201,1009)]
(p/'sparse-lucas-budget.json').write_text(json.dumps(res,indent=2)+'\n')
print(res)
