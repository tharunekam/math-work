"""Search published and wheel-conditioned first-kind Cunningham chains."""
from pathlib import Path
from collections import Counter
import gzip
import hashlib
import json
import math
import numpy as np
from sympy import isprime

from certificates import PrimeCertificates, check_primes, evaluate, small_primes

HERE=Path(__file__).parent
W=360360
F=90090*19*23*29*31*37
R=3*pow(F,-1,17)%17
V0=1000000000+1031
COUNT=2**27
BASE_LENGTH=6
CAP=4000

def generated_seeds():
    U0=F*(17*V0+R)
    A=17*F
    alive=np.ones(COUNT,dtype=np.bool_)
    for p in small_primes(CAP):
        if A%p==0:
            assert all(((U0<<j)-1)%p for j in range(BASE_LENGTH))
            continue
        for r in {(pow((A<<j)%p,-1,p)*(1-(U0<<j)))%p for j in range(BASE_LENGTH)}:
            alive[r::p]=False
    survivors=np.flatnonzero(alive)
    hits=[]
    for d in survivors:
        v=V0+int(d); u=F*(17*v+R)
        if all(isprime((u<<j)-1) for j in range(BASE_LENGTH)):
            length=BASE_LENGTH
            while isprime((u<<length)-1): length+=1
            hits.append({'length':length,'p':str(u-1),'v':v})
    return len(survivors),hits

def run():
    pub=json.loads((HERE/'published-seeds.json').read_text())
    pre,hits=generated_seeds()
    print('generated parameter survivors',pre,'tested chains',len(hits),flush=True)
    print('published seeds',len(pub),flush=True)
    cert=PrimeCertificates()
    parts={}
    for category,seeds in [('published',pub),('generated',hits)]:
        rows=[]; independent={}; all_endpoints=set(); wheel_seeds=0; checked_terms=0
        for seed in seeds:
            p0=int(seed['p']); u=p0+1; length=seed['length']
            # A chain length L supplies all dyadic cofactors through s<L.
            for j in range(length): all_endpoints.add(u<<j)
            exps=[s for s in range(length) if (u<<s)>2*10**13 and (u<<s)%W==0]
            if not exps: continue
            wheel_seeds+=1
            for j in range(length):
                p=(u<<j)-1
                assert isprime(p)
                cert.certify(p)
                checked_terms+=1
            for s in exps:
                n=u<<s
                if category=='generated':
                    assert n>2*10**13
                if n in independent:
                    continue
                row=evaluate(n,cert)
                row.update(seed_prime=p0,chain_length=length,exponent=s)
                rows.append(row);independent[n]=True
        hist=Counter(row['first_failure'] for row in rows)
        assert None not in hist
        best=max(rows,key=lambda r:(r['first_failure'],-r['n'])) if rows else None
        parts[category]={'seed_count':len(seeds),'wheel_admissible_seeds':wheel_seeds,
            'candidate_endpoints_before_wheel_and_bound':len(all_endpoints),
            'wheel_endpoints_above_two_e13':len(rows),'chain_terms_certified_on_eligible_seeds':checked_terms,
            'first_failure_histogram':dict(sorted(hist.items())),'best':best,'rows':rows}
        print(category,{k:v for k,v in parts[category].items() if k not in ['rows','best']},flush=True)
    assert not ({r['n'] for r in parts['published']['rows']} & {r['n'] for r in parts['generated']['rows']})
    checked=check_primes(json.loads(json.dumps(cert.entries)))
    print('All',len(checked),'recursive prime certificates verified.',flush=True)
    packet={'published_input_sha256':hashlib.sha256((HERE/'published-seeds.json').read_bytes()).hexdigest(),
       'generated_domain':{'F':F,'R':R,'start_v':V0,'count':COUNT,'min_length':BASE_LENGTH,'sieve_prime_bound':CAP,
                           'min_u':F*(17*V0+R),'max_u':F*(17*(V0+COUNT-1)+R),'post_sieve':pre},
       'generated_seeds':hits,'parts':parts,'prime_certificates':cert.entries}
    raw=(json.dumps(packet,separators=(',',':'))+'\n').encode()
    (HERE/'evidence.json.gz').write_bytes(gzip.compress(raw,mtime=0))
    for part in parts.values():part.pop('rows')
    result={'generated_domain':packet['generated_domain'],'parts':parts,'certified_distinct_primes':len(checked),
       'evidence_sha256':hashlib.sha256(raw).hexdigest(),'full_witnesses':0}
    (HERE/'result.json').write_text(json.dumps(result,indent=2)+'\n')

if __name__=='__main__':run()
