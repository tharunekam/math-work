"""Independently validate the Cunningham-derived rows using elementary Lucas certificates."""
import hashlib,json
from pathlib import Path
from math import gcd, isqrt, prod
from functools import cache
from sympy import factorint
base=Path(__file__).resolve().parent
load=lambda k:json.loads((base/k).read_text())
rows=load('cunningham-rows.json');core={2,3,5,7,13,41,127,163,1303,3301,3361,8191}
proofs={}
@cache
def certify(q):
    if q<=10**6:
        assert q>=2 and all(q%k for k in range(2,isqrt(q)+1))
        return
    fs=factorint(q-1); assert prod(p**e for p,e in fs.items()) == q-1
    ev=[]
    for p,e in fs.items():
        p=int(p);e=int(e);certify(p)
        a=next(j for j in range(2,1000) if pow(j,q-1,q)==1 and gcd(pow(j,(q-1)//p,q)-1,q)==1)
        ev.append([p,e,a])
    proofs[str(q)]=ev
for d,ps in rows:
    assert ps and pow(4,d,ps[0])==ps[0]-1
    assert ps[-1]<=18128 and all(p not in core for p in ps)
    for p in ps:certify(p)
    assert all((p+1)%q==0 for p,q in zip(ps,ps[1:]))
(base/'cunningham-prime-certificates.json').write_text(json.dumps(proofs,sort_keys=True)+'\n')
@cache
def verify(q):
    if q<=10**6:return 2<=q and all(q%k for k in range(2,isqrt(q)+1))
    data=proofs[str(q)]
    return (len(set(p for p,e,a in data))==len(data) and prod(p**e for p,e,a in data)==q-1
            and all(e>0 and p<q and verify(p) and pow(a,q-1,q)==1 and gcd(pow(a,(q-1)//p,q)-1,q)==1 for p,e,a in data))
assert all(verify(p) for d,ps in rows for p in ps)
known={k for fname in ('exponent_rows.json','extended_rows.json','cunningham-rows.json') for k,_ in load(fname)}|{3,5,7}
first=next(n for n in range(3,30001,2) if all(n%k for k in range(2,isqrt(n)+1)) and n%8 in (1,3) and n not in known)
print(json.dumps({'source':'https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt','table':'2LM','new_row_count':len(rows),'certified_primes_above_one_million':len(proofs),'first_unexcluded_odd_prime':first,'input_sha256':hashlib.sha256((base/'cunningham-rows.json').read_bytes()).hexdigest(),'result':'passed'},indent=2))
