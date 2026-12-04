"""Independently replay the seed search, wheel and exact first-failure certificates."""
from collections import Counter
from pathlib import Path
from math import gcd, isqrt, prod
import gzip
import hashlib
import json
import numpy as np
from sympy import factorint,primerange
from certificates import check_primes,read_powers

HERE=Path(__file__).parent
W=360360

def sprp(n,base):
    d=n-1
    s=0
    while d%2==0:
        d//=2;s+=1
    z=pow(base,d,n)
    if z in (1,n-1):
        return True
    for _ in range(s-1):
        z=z*z%n
        if z==n-1:return True
    return False

def detect_composite(n):
    for a in (2,3,5,7,11,13,17,19,23,29,31,37,41):
        if not sprp(n,a):return a
    factors=factorint(n)
    assert len(factors)>1 or sum(factors.values())>=2
    return 0

def prior(n):
    for a,t0,end in [(178097715235440,112297904,179406767),(7302006324653040,410845988,679281443)]:
        if n%a==0 and t0<=n//a<=end:return True
    if n%W==0:
        b=4492018966420181444303;c=215441
        y=n//W-b
        if y>=0 and y%c==0:
            x=isqrt(y//c)
            if x*x==y//c and 123456789<=x<=391892244:return True
    return 10**24<=n<=10**24+392979441335480

def recover_candidates(g):
    F,R,first,count,L,limit=[g[k] for k in ('F','R','start_v','count','min_length','sieve_prime_bound')]
    assert F==90090*19*23*29*31*37 and F*R%17==3 and L==6
    assert count==2**27 and first==1000001031 and limit==4000
    U=lambda v:F*(17*v+R)
    rules=[]
    for p in reversed(list(primerange(2,limit+1))):
        if 17*F%p==0:
            assert all((U(first)<<j)%p!=1 for j in range(L))
            continue
        for j in range(L):
            r=(pow((F<<j)%p,-1,p)-R)*pow(17,-1,p)%p
            assert ((U(r)<<j)-1)%p==0
            rules.append((p,r))
    positives=[]
    total=0; composite_by_two=0
    for start in range(first,first+count,2**22):
        size=min(first+count-start,2**22)
        excluded=np.zeros(size,dtype=np.bool_)
        for p,r in rules:
            excluded[(r-start)%p::p]=True
        for off in np.flatnonzero(~excluded):
            v=start+int(off);u=U(v);total+=1
            if any(not sprp((u<<j)-1,2) for j in range(L)):
                composite_by_two+=1
                continue
            positives.append(v)
    return positives,total,composite_by_two


def recover_seeds(g,chain_primes,expected,cache):
    positives,total,composite_by_two=cache if cache is not None else recover_candidates(g)
    assert g['post_sieve']==total
    confirmed={}
    for v in positives:
        u=g['F']*(17*v+g['R'])
        if v not in expected:
            # A single failed strong probable-prime test or a proper factor proves rejection.
            candidates=[(u<<j)-1 for j in range(g['min_length']) if (u<<j)-1 not in chain_primes]
            assert candidates
            assert any(any(not sprp(m,a) for a in (2,3,5,7,11,13,17,19,23,29,31,37,41))
                       or len(factorint(m))>1 or any(e>1 for e in factorint(m).values())
                       for m in candidates)
            continue
        length=expected[v]
        assert all((u<<j)-1 in chain_primes for j in range(length))
        detect_composite((u<<length)-1)
        confirmed[v]=length
    assert confirmed==expected
    return {'initial_prefix_indices':g['count'],'sieve_survivors':total,
            'base2_exclusions':composite_by_two,'certified_chain_starts':len(confirmed)}


def run(cache=None):
    data=gzip.decompress((HERE/'evidence.json.gz').read_bytes()); packet=json.loads(data)
    ps=check_primes(packet['prime_certificates'])
    pubraw=(HERE/'published-seeds.json').read_bytes()
    assert hashlib.sha256(pubraw).hexdigest()==packet['published_input_sha256']
    pub=json.loads(pubraw); gen=packet['generated_seeds']; g=packet['generated_domain']
    res={'source_sha256':hashlib.sha256(data).hexdigest(),'distinct_certified_primes':len(ps),'parts':{}}
    res['independent_seed_search']=recover_seeds(g,ps,{r['v']:r['length'] for r in gen},cache)
    previous=set()
    for lab,seeds in [('published',pub),('generated',gen)]:
        rows=packet['parts'][lab]['rows']; desired=set()
        for seed in seeds:
            u=int(seed['p'])+1;L=seed['length']
            if lab=='generated': assert u==g['F']*(17*seed['v']+g['R'])
            for s in range(L):
                n=u<<s
                if n>2*10**13 and n%W==0:
                    desired.add(n)
                    assert all((u<<j)-1 in ps for j in range(L))
        assert {r['n'] for r in rows}==desired and len(rows)==len(desired)
        assert not desired.intersection(previous) and not any(prior(n) for n in desired)
        previous.update(desired)
        h=Counter(); h3=Counter();h5=Counter()
        for r in rows:
            n=r['n'];kfail=r['first_failure'];s=r['exponent'];tests=r['tests']
            assert n==(r['seed_prime']+1)<<s and len(tests)==kfail
            for k,row in enumerate(tests,1):
                f=read_powers(row['factors'])
                assert row['k']==k and set(f)<=ps and prod(p**e for p,e in f.items())==n-k
                assert prod(e+1 for e in f.values())==row['tau'] and (row['tau']>k+2)==(k==kfail)
            for i in range(s+1):
                k=1<<i; q=n//k-1
                assert q in ps and q%2==1 and k*q==n-k and 2*(i+1)<=k+2
            h[kfail]+=1
            if s>=3:h3[kfail]+=1
            if s>=4:h5[kfail]+=1
        best=max(rows,key=lambda r:(r['first_failure'],-r['n']))
        for row in best['tests']:
            assert factorint(best['n']-row['k'])==read_powers(row['factors'])
        res['parts'][lab]={'endpoints':len(rows),'first_failure':dict(sorted(h.items())),
            'guaranteed_through_dyadic_8_histogram':dict(sorted(h3.items())),
            'guaranteed_through_dyadic_16_histogram':dict(sorted(h5.items())),
            'best':best,'full_witnesses':0}
    (HERE/'replay.json').write_text(json.dumps(res,indent=2)+'\n')
    print(res['independent_seed_search'],[(c,x['endpoints'],x['first_failure']) for c,x in res['parts'].items()])

if __name__=='__main__':run()
