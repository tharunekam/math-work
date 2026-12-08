"""Recheck all row, primitive-root, and factorization certificates with standard Python."""
from pathlib import Path
from functools import cache
from math import isqrt, prod
import json,hashlib
base=Path(__file__).resolve().parent
allnames=['exponent_rows.json','extended_rows.json','cunningham-rows.json']
rows=sum((json.loads((base/name).read_text()) for name in allnames),[])
records=json.loads((base/'all-pratt-data.json').read_text());certs={q:(a,fs) for q,a,fs in records};assert len(certs)==len(records)
@cache
def prime(q):
    if q<=10**6:return 2<=q and all(q%k for k in range(2,isqrt(q)+1))
    a,fs=certs[q]
    return (len(fs)==len({p for p,e in fs}) and prod(p**e for p,e in fs)==q-1 and pow(a,q-1,q)==1 and all(e>0 and 2<=p<q and prime(p) and pow(a,(q-1)//p,q)!=1 for p,e in fs))
anchors={2,41,8191,3,5,7,13,127,163,1303,3301,3361}
for d,ps in rows:
    assert ps and all(prime(q) and q not in anchors for q in ps)
    assert pow(4,d,ps[0])==ps[0]-1 and all((p+1)%q==0 for p,q in zip(ps,ps[1:])) and ps[-1]<=18128
assert len({d for d,ps in rows})==len(rows)
forbidden={3,5,7}|{d for d,ps in rows}
first=next(d for d in range(2,30001) if d%8 in (1,3) and all(d%f for f in forbidden))
assert first==1523
print(json.dumps({'session':'sess-20261208-1548-a6cb','verified_distinct_rows':len(rows),'full_pratt_certificates':len(certs),'trial_division_cutoff':10**6,'smallest_nontrivial_unexcluded_divisor':first,'source_table':'https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt','source_sha256':{f:hashlib.sha256((base/f).read_bytes()).hexdigest() for f in allnames+['all-pratt-data.json']},'result':'passed'},indent=2))
