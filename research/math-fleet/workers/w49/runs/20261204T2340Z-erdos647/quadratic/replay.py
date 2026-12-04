"""Verify the quadratic residue sieve, primality certificates and best first failure."""
import json
import math
import hashlib
from collections import Counter
from pathlib import Path

import numpy as np
from sympy import factorint, primerange, sqrt_mod

HERE=Path(__file__).parent
from certificates import check_primes, read_powers, product


def recover(packet):
    W,C,B=[packet[k] for k in ('wheel','quadratic_C','quadratic_B')]
    ks=packet['shifts']
    first,last=packet['first_x'],packet['last_x']
    assert W==360360 and C==17*19*23*29 and first==123456789 and last-first+1==packet['count']
    assert (W*B)%17==16
    n=lambda x: W*(C*x*x+B)
    assert n(first)==packet['n_min'] and n(last)==packet['n_max'] and n(first)>5*10**24
    assert all(W%k==0 and (k*25000)**2<n(first)-k and 4*sum(not k%d for d in range(1,k+1))>k+2 for k in ks)
    crt_product=1
    for p,b,maximum in packet['crt_choices']:
        # Independently count allowed parameters for every shift of the quadratic image.
        target={k*pow(W,-1,p)%p for k in ks}
        max_throughput=max(sum((trial+C*x*x)%p not in target for x in range(p)) for trial in range(p))
        assert max_throughput==maximum==sum((b+C*x*x)%p not in target for x in range(p))
        assert B%p==b
        crt_product*=p
    assert 0<=B<crt_product
    rules=[]
    for p in reversed(list(primerange(17,25001))):
        if C%p==0:
            assert W*B%p not in {k%p for k in ks}
            continue
        residues=set()
        for k in ks:
            # Test q_k=(W/k)*(C*x²+B)-1 directly in F_p.
            rhs=(pow(W//k,-1,p)-B)*pow(C,-1,p)%p
            residues.update(int(r) for r in sqrt_mod(rhs,p,all_roots=True))
        if residues:
            for r in residues:
                assert n(r)%p in {k%p for k in ks}
            rules.append((p,sorted(residues,reverse=True)))
    survivors=[]
    for lo in range(first,last+1,2**22):
        length=min(2**22,last-lo+1)
        killed=np.zeros(length,dtype=np.bool_)
        for p,rs in rules:
            for r in rs:
                killed[(r-lo)%p::p]=True
        survivors.extend(lo+int(i) for i in np.flatnonzero(~killed))
    return survivors,len(rules)


def check(source, recovered=None):
    packet=json.loads(source)
    W,C,B=[packet[k] for k in ('wheel','quadratic_C','quadratic_B')]
    n=lambda x: W*(C*x*x+B)
    survivors,active=recovered if recovered is not None else recover(packet)
    assert active==packet['active_prime_rows']
    assert survivors==[r['x'] for r in packet['rows']]
    primes=check_primes(packet['primality_certificates'])
    hist=Counter()
    best=None
    for row in packet['rows']:
        assert row['n']==n(row['x']) and row['first_failure'] is not None
        assert row['first_failure']==len(row['tests'])
        hist[row['first_failure']]+=1
        for k,test in enumerate(row['tests'],1):
            fs=read_powers(test['factors'])
            assert test['k']==k and set(fs)<=primes and product(fs)==row['n']-k
            assert math.prod(e+1 for e in fs.values())==test['tau']
            assert (test['tau']>k+2)==(k==row['first_failure'])
        if best is None or row['first_failure']>best['first_failure']:
            best=row
    # Independent factorization engine for every predecessor of the best survivor.
    if best is not None:
        for test in best['tests']:
            assert factorint(best['n']-test['k'])==read_powers(test['factors'])
    return {'source_sha256':hashlib.sha256(source).hexdigest(),'tested_endpoints':packet['count'],
            'independently_recovered_survivors':len(survivors),'certified_primes':len(primes),
            'first_failure_histogram':dict(sorted(hist.items())),'full_witnesses':0,
            'independent_best_factorizations':best}


if __name__=='__main__':
    result=check((HERE/'quadratic-evidence.json').read_bytes())
    (HERE/'replay.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='independent_best_factorizations'}))
