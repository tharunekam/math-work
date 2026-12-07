"""Certify a whole prime-row cover and its CRT translate independently."""
from hashlib import sha256
import json
import math
from pathlib import Path
import sys

def verify(path):
    d=json.loads(path.read_text())
    rows=dict(d['rows'])
    x=d['cutoff']
    allowed=[p for p in range(2,x+1) if p%5 in {2,3} and all(p%i for i in range(2,math.isqrt(p)+1))]
    assert sorted(rows)==allowed and len(d['rows'])==len(rows)
    assert all(0<=rows[p]<p for p in allowed)
    low,high=d['lo'],d['hi']
    length=high-low+1
    A,Q=0,1
    for p in allowed:
        A+=Q*((low-rows[p]-A)*pow(Q,-1,p)%p)
        Q*=p
    assert 0<=A<Q
    # Reconstruct all least permitted prime divisors from the single CRT origin.
    w=[0]*length
    for p in reversed(allowed):
        for j in range(-A%p,length,p):w[j]=p
    assert length==d['sites'] and all(p>1 and (A+j)%p==0 for j,p in enumerate(w))
    return {'cutoff':x,'sites':length,'prime_count':len(allowed),'origin_hex':hex(A),
            'origin_bits': A.bit_length(),'modulus_bits':Q.bit_length(),
            'modulus_sha256':sha256(hex(Q).encode()).hexdigest(),
            'witness_le32_sha256':sha256(b''.join(p.to_bytes(4,'little') for p in w)).hexdigest()}

if __name__=='__main__':
    print(json.dumps(verify(Path(sys.argv[1])),indent=2))
