"""Exact terminal primality certificates in Z/NZ[x]/(x² - P*x + 1).
For any prime r dividing N, the roots are distinct modulo r by the discriminant
check. The two roots are reciprocals. The Frobenius map on the roots either
fixes each one or swaps them. Thus the order of x modulo r divides r-1 or r+1.
The power checks make that order exactly N+1. Indeed, whenever q divides N+1
and is prime, the coefficient gcd proves that x^((N+1)/q) differs from 1
modulo every r. Therefore N+1 <= r+1, whence r=N and N is prime.
"""
from pathlib import Path
from math import gcd,isqrt
from hashlib import sha256
from ast import literal_eval
import json, re, sys, tarfile
if not __debug__:
    raise RuntimeError("Enable Python assertions")
with tarfile.open(Path(sys.argv[1]) / "registered-5849-sources.tar.gz", "r:gz") as packet:
    raw=packet.extractfile("WitegPruneRow5849.lean").read()
assert sha256(raw).hexdigest()=="1793265111e8dbb02def8b0b6369351acad3160754e1bd67d45200fd2378c825"
terms=literal_eval(re.search(r"def cfg : Header := ⟨5849,53,false,(\[[\d, ]+\])",raw.decode())[1])
assert len(terms)==len(set(terms))==13
assert all(n>2 and n%2 for n in terms)
assert all(5849%d for d in range(2,isqrt(5849)+1))
def cert(n,p):
    if gcd(p*p-4,n)!=1: return False
    # a*x+b times c*x+d modulo x^2-p*x+1
    def mul(u,v):
        a,b=u
        c,d=v
        return ((p*a*c+a*d+b*c)%n,(b*d-a*c)%n)
    def xp(e):
        u=(0,1)
        for bit in bin(e)[2:]:
            u=mul(u,u)
            if bit=="1": u=mul(u,(1,0))
        return u
    if xp(n+1)!=(0,1): return False
    m=n+1
    for q in [2,5849]:
        if m%q==0:
            a,b=xp((n+1)//q)
            if gcd(n,a,b-1)!=1: return False
            while m%q==0: m//=q
    assert m==1
    return True
witnesses=[4,4,3,3,4,3,4,3,3,3,4,3,3]
proofs=[]
for n,p in zip(terms,witnesses,strict=True):
    assert cert(n,p),(n,p)
    proofs.append({"N":str(n),"P":p})
print(json.dumps(proofs,indent=2))

