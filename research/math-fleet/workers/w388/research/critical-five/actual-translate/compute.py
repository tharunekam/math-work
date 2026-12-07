"""Build and independently check an actual CRT translate of the prime cover."""
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import sys


def primes_to(x):
    primes=[]
    for n in range(2,x+1):
        limit=isqrt(n)
        prime=True
        for p in primes:
            if p>limit:
                break
            if n%p==0:
                prime=False
                break
        if prime:
            primes.append(n)
    return primes


def origin(path):
    c=json.loads(path.read_text())
    x,N=c["cutoff"],c["center"]
    primes=[p for p in primes_to(x) if p%5 in (2,3)]
    A,Q=0,1
    override={}
    for p,q,r,o in c["moves"]:
        for modulus,target in ((p,q),(q,p),(r,o)):
            signed=target if target%5==2 else -target
            override[modulus]=(N+(signed-2)//5)%modulus
    for p in primes:
        residue=override.get(p,(N-2*pow(5,-1,p))%p)
        A+=Q*((-residue-A)*pow(Q,-1,p)%p)
        Q*=p
    assert 0<A<Q
    n=2*N+1
    # Derive every witness from the translate alone, independently of the rows.
    witness=[0]*n
    for p in reversed(primes):
        first=(-A)%p
        for j in range(first,n,p):
            witness[j]=p
    assert all(p>1 and (A+j)%p==0 for j,p in enumerate(witness))
    return {"cutoff":x, "sites":n, "prime_count":len(primes),
            "origin_hex":hex(A), "modulus_bits":Q.bit_length(),
            "origin_bits":A.bit_length(),
            "modulus_sha256":sha256(hex(Q).encode()).hexdigest(),
            "witness_le32_sha256":sha256(b"".join(p.to_bytes(4,"little") for p in witness)).hexdigest()}


if __name__=="__main__":
    print(json.dumps(origin(Path(sys.argv[1])),indent=2))

