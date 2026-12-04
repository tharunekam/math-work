"""Independently check prime witnesses and optionally all clipped counts in an exact progression."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from struct import iter_unpack
from sympy import isprime
from verify_candidate import sums

def audit(receipt,witness,full=False,stride=1):
    run=json.loads(receipt.read_text().splitlines()[-1])
    n0=run['first_n'];m=run['modulus'];clamp=run['clamp'];total=run['every_member_prime_checked']
    assert n0+(total-1)*m==run['last_n']<=run['hi']<run['last_n']+m
    assert n0% m==run['residue'] and n0-m<run['lo']<=n0
    rows=sums(run['hi'])
    payload=witness.read_bytes()
    assert len(payload)==2*total
    hist=Counter()
    checked=0
    for k,(index,) in enumerate(iter_unpack('<H',payload)):
        if k%stride:continue
        n=n0+k*m
        if index==65535:assert not any(isprime(n-x) for x in rows if x<=n-3)
        else:
            assert index<len(rows)
            p=n-rows[index]
            assert p>=3 and p%2 and isprime(p)
        if full: hist[min(clamp,sum(isprime(n-x) for x in rows if x<=n-3))]+=1
        checked+=1
    if full:
        assert stride==1 and list(hist[i] for i in range(clamp+1))==run['prime_histogram_clamped']
    return {'prime_witnesses_checked':checked,'total_n':total,'stride':stride,
            'full_counts_recomputed':full,'sha256':sha256(payload).hexdigest()}

p=argparse.ArgumentParser()
p.add_argument('receipt',type=Path)
p.add_argument('witness',type=Path)
p.add_argument('--full',action='store_true')
p.add_argument('--stride',type=int,default=1)
args=p.parse_args()
print(json.dumps(audit(args.receipt,args.witness,args.full,args.stride)))
