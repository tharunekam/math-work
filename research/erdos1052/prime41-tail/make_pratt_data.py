"""Produce complete single-witness Pratt certificates for all three row collections."""
import json,hashlib
from functools import cache
from math import isqrt,prod
from pathlib import Path
from sympy import factorint
base=Path(__file__).resolve().parent
load=lambda f:json.loads((base/f).read_text())
partial=load('extended_prime_certificates.json')
inputs=['exponent_rows.json','extended_rows.json','cunningham-rows.json']
rows=sum((load(f) for f in inputs),[])
nodes=[];trial=10**6
@cache
def build(q):
    if q<=trial:
        assert q>=2 and all(q%k for k in range(2,isqrt(q)+1));return
    fs={p:e for p,e,_ in partial.get(str(q),[])}
    rem=(q-1)//prod(p**e for p,e in fs.items())
    for p,e in factorint(rem).items(): fs[int(p)]=fs.get(int(p),0)+int(e)
    assert prod(p**e for p,e in fs.items())==q-1
    for p in sorted(fs):build(p)
    w=next(w for w in range(2,5000) if pow(w,q-1,q)==1 and all(pow(w,(q-1)//p,q)!=1 for p in fs))
    nodes.append([q,w,sorted(fs.items())])
for d,ps in rows:
    for q in ps:build(q)
nodes.sort(key=lambda n:n[0]);(base/'all-pratt-data.json').write_text(json.dumps(nodes,separators=(',',':'))+'\n')
print(len(rows),len(nodes),max(q for q,w,fs in nodes),flush=True)
