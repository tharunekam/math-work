"""Check exact prime and successor-chain certificates with the Python standard library."""
import json
from functools import cache
from hashlib import sha256
from math import gcd,isqrt,prod
from pathlib import Path

directory=Path(__file__).parent
def load(name):return json.loads((directory/name).read_text())
proofs=load('extended_prime_certificates.json')
rows=load('extended_rows.json')
core={2,3,5,7,13,41,127,163,1303,3301,3361,8191}

@cache
def prime(q):
    if q<=1:return False
    if q<10**10:return all(q%a for a in range(2,isqrt(q)+1))
    powers=proofs[str(q)]
    if len({p for p,e,a in powers})!=len(powers):return False
    F=prod(p**e for p,e,a in powers)
    if (q-1)%F!=0 or F*F<=q:return False
    return all(2<=p<q and e>0 and prime(p)
               and pow(a,q-1,q)==1 and gcd(pow(a,(q-1)//p,q)-1,q)==1
               for p,e,a in powers)

for d,chain in rows:
    assert all(prime(q) and q not in core for q in chain)
    assert pow(4,d,chain[0])==chain[0]-1
    assert all((q+1)%p==0 for q,p in zip(chain,chain[1:]))
    assert chain[-1]<=18128

excluded={d for d,c in load('exponent_rows.json')}|{d for d,c in rows}|{3,5,7}
first=next(p for p in range(3,30001,2) if prime(p) and p%8 in (1,3) and p not in excluded)
assert first==443
print(json.dumps({
    'session':'sess-20261208-1548-a6cb',
    'additional_half_exponent_divisors':[d for d,c in rows],
    'method':'complete trial division below 10^10, Pocklington above that threshold',
    'arbitrary_precision_prime_certificates':len(proofs),'first_unexcluded_odd_prime':first,
    'inputs':{f:sha256((directory/f).read_bytes()).hexdigest() for f in
              ('exponent_rows.json','extended_rows.json','extended_prime_certificates.json')},
    'result':'passed',
},indent=2))
