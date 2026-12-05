"""Independently verify an indexed synchronized-chain shard and its exact arithmetic."""
import argparse
import gzip
import hashlib
import json
import math
import resource
import time
from pathlib import Path
from collections import Counter
from certificates import check_primes, read_powers, product, factorization

HERE=Path(__file__).resolve().parent
K=20952672380640
R=13*pow(K,-1,17)%17
FORMS=(12,6,8,3,4,2,1)
START=100000111
COUNT=2**29
BOUND=4000
BLOCK=2**19

def proven_composite(q,b):
    if not q%2:
        return q!=2
    d=q-1
    while d%2==0:d//=2
    y=pow(b,d,q)
    if y==1:return False
    while d<q-1:
        if y==q-1:return False
        y=y*y%q
        d*=2
    return True

def recover(start,count):
    prime_list=[p for p in range(2,BOUND+1) if all(p%i for i in range(2,math.isqrt(p)+1))]
    masks=[]
    for p in reversed(prime_list):
        if not K*17%p:
            for d in FORMS:
                assert 17*(K//d)%p==0 and ((K//d)*R-1)%p!=0
            continue
        word=0
        for d in FORMS:
            r=(d*pow(K,-1,p)-R)*pow(17,-1,p)%p
            assert K*(17*r+R)%p==d%p
            word|=1<<r
        span=p
        while span<BLOCK+p:
            word|=word<<span
            span*=2
        masks.append((p,word))
    screened=0
    survivors=[]
    for lo in range(start,start+count,BLOCK):
        size=min(BLOCK,start+count-lo)
        excluded=0
        for p,word in masks:
            excluded |= word>>(lo%p)
        remaining=(((1<<size)-1) & ~excluded).to_bytes((size+7)//8,'little')
        # Iterate the rare survivor bits without repeatedly copying the full block integer.
        for j,byte in enumerate(remaining):
            while byte:
                bit=byte&-byte
                v=lo+8*j+bit.bit_length()-1
                n=K*(17*v+R)
                screened+=1
                if all(not proven_composite(n//d-1,3) for d in FORMS):
                    survivors.append(v)
                byte^=bit
    return screened,survivors

def check(start,count,directory,cache=None):
    t=time.monotonic()
    raw=gzip.decompress((directory/'evidence.json.gz').read_bytes())
    packet=json.loads(raw);d=packet['domain']
    assert d['coefficient']==K and d['residue']==R and d['modulus']==17 and K*R%17==13
    assert d['start_index']==start and d['count']==count and d['final_index']==start+count-1
    assert set(d['required_divisors'])==set(FORMS) and d['sieve_prime_bound']==BOUND
    assert d['n_min']==K*(17*start+R) and d['n_max']==K*(17*(start+count-1)+R)
    assert d['n_min']//max(FORMS)-1>BOUND and K%360360==0
    for divisor in FORMS:
        assert K%divisor==0
        for p in (2,3):
            assert divisor%p or (K//divisor)%p==0
        tau=sum(divisor%i==0 for i in range(1,divisor+1))
        assert divisor==1 or 3*tau>divisor+2
    # At k=1 n−1 is 2 mod 3 and cannot be a prime square.
    assert K%3==0
    screened,strongs=cache if cache is not None else recover(start,count)
    assert screened==packet['small_prime_survivors']
    rows=packet['rows'];accepted={r['v'] for r in rows}
    assert len(rows)==len(accepted) and accepted.issubset(strongs)
    for v in set(strongs)-accepted:
        n=K*(17*v+R)
        assert any(proven_composite(n//d-1,2) or factorization(n//d-1)!={n//d-1:1} for d in FORMS)
    for exc in packet['base2_pseudoprime_tuple_rejections']:
        q=exc['q']; powers=read_powers(exc['factorization'])
        assert q in [K*(17*exc['v']+R)//d-1 for d in FORMS] and product(powers)==q and sum(powers.values())>=2
    ps=check_primes(packet['prime_certificates'])
    hist=Counter();best=None
    for row in rows:
        v=row['v'];n=row['n'];tests=row['tests'];fail=row['first_failure']
        assert start<=v<start+count and n==K*(17*v+R) and all(n//d-1 in ps for d in FORMS)
        for divisor in (16,32):
            q=n//divisor-1; prime=row['dyadic_extension_'+str(divisor)]
            if prime: assert q in ps
            else: assert proven_composite(q,3) or proven_composite(q,2) or factorization(q)!={q:1}
        if fail is not None:
            assert type(fail) is int and 1 <= fail < n
            assert len(tests) == fail
        else:
            assert (len(tests)+3)**6 >= 139**6*n
        for k,test in enumerate(tests,1):
            fs=read_powers(test['factors'])
            assert test['k']==k and product(fs)==n-k and set(fs)<=ps
            assert math.prod(e+1 for e in fs.values())==test['tau'] and (test['tau']>k+2)==(k==fail)
        hist[fail]+=1
        if best is None or ((fail or 10**20),-n)>((best['first_failure'] or 10**20),-best['n']):best=row
    receipt={'domain':d,'evidence_sha256':hashlib.sha256(raw).hexdigest(),'sieve_survivors':screened,
             'base3_tuple_survivors':len(strongs),'certified_joint_tuples':len(rows),'certified_primes':len(ps),
             'first_failure_histogram':dict(sorted(hist.items(),key=lambda z:z[0] or 10**20)),
             'best':best,'full_witnesses':hist[None]}
    (directory/'replay.json').write_text(json.dumps(receipt,indent=2)+'\n')
    elapsed=time.monotonic()-t
    perf={'seconds':elapsed,'parameters_per_second':count/elapsed,'peak_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    (directory/'replay-performance.json').write_text(json.dumps(perf,indent=2)+'\n')
    print('verified',len(rows),hist,perf,flush=True)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--start-index',type=int,default=START)
    cli.add_argument('--count',type=int,default=COUNT)
    cli.add_argument('--output-dir',type=Path,default=HERE)
    args=cli.parse_args()
    check(args.start_index,args.count,args.output_dir)
