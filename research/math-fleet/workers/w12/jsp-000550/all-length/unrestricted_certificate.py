#!/usr/bin/env python3
"""Replay two full finite methods; cross-check both against original LCMs in small cases."""
import argparse
import hashlib
import json
import math
import subprocess
from fractions import Fraction
from pathlib import Path

from denominator_six_certificate import exp_upper

HERE=Path(__file__).resolve().parent
B=2898242
MASK=(1<<64)-1


def invoke(binary,bound):
    out=subprocess.run([binary,str(bound)],text=True,capture_output=True,check=True).stdout
    assert 'HIT' not in out and 'MATCH' not in out
    return {k:int(v) for k,v in (line.split() for line in out.splitlines())}


def weight(v):
    v=(v+0x9e3779b97f4a7c15)&MASK
    v=((v^(v>>30))*0xbf58476d1ce4e5b9)&MASK
    v=((v^(v>>27))*0x94d049bb133111eb)&MASK
    return v^(v>>31)


def direct(bound):
    primes=[p for p in range(2,2*bound) if all(p%i for i in range(2,math.isqrt(p)+1))]
    primeset=set(primes)
    triples=mks=singleton=maxk=0
    observed_overlaps=[]
    for k in range(1,bound):
        v=[math.lcm(*range(n+1,n+k+1)) for n in range(bound)]
        for m in range(k,bound):
            triples+=m-k+1
            if not any(t in primeset for t in range(m+1,m+k+1)):
                mks+=1
                singleton+=k==1
                maxk=max(maxk,k)
            assert v[m] not in v[:m-k+1]
            if k==5 and m>=1 and v[m]==v[m-1]:
                observed_overlaps.append((m-1,m))
    assert (4,5) in observed_overlaps
    powers=[]
    for p in primes:
        t=p
        while t<2*bound:
            powers.append(t)
            t*=p
    hash_controls=0
    for k in range(1,13):
        for n in range(bound):
            terms=range(n+1,n+k+1)
            l=math.lcm(*terms)
            direct_hash=sum(weight(t) for t in powers if t>k and l%t==0)&MASK
            counted=sum(weight(t) for i in terms for t in powers if t>k and i%t==0)&MASK
            assert direct_hash==counted
            hash_controls+=1
    return dict(triples=triples,prime_free_m_k=mks,singletons=singleton,max_k=maxk,
                original_lcm_hash_controls=hash_controls,overlap_example=[4,5])


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--powers',type=Path,required=True)
    ap.add_argument('--fingerprint',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    args=ap.parse_args()
    sub=160
    small=direct(sub)
    def both(bound):
        a,b=invoke(args.powers,bound),invoke(args.fingerprint,bound)
        assert a['prime_free_m_k']==b['later_hashes_stored']+b['singleton_immediate']
        assert a['max_k']==b['max_k'] and a['singleton_cases']==b['singleton_immediate']
        assert a['hits']==b['disjoint_fingerprint_matches']==0
        return a,b
    small_a,small_b=both(sub)
    assert (small_a['max_k'],small_a['prime_free_m_k'],small_a['singleton_cases'])==(small['max_k'],small['prime_free_m_k'],small['singletons'])
    full_a,full_b=both(B)
    c=Fraction(103883,100000)
    L=111*Fraction(74,5)**2
    assert exp_upper(Fraction(74,5))<B and L>24000
    assert 1+Fraction(B+1)/L<Fraction(B,24000)
    assert exp_upper(10*c)<48000
    assert exp_upper(2*c*(Fraction(34,10)+Fraction(3,2)))<32000
    files=[Path(__file__),HERE/'unrestricted_box.cpp',HERE/'unrestricted_fingerprint.cpp',
           HERE/'denominator_six_certificate.py',args.powers,args.fingerprint]
    out=dict(all_passed=True,unrestricted_original_statement_finite_domain={'later_start_below':B,'all_disjoint_triples':(B-1)*B*(B+1)//6},
             exact_prime_power_search=full_a,independent_full_fingerprint=full_b,
             independent_direct_small_box={'bound':sub,**small},rational_inequality_checks=True,
             source_sha256={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files})
    args.out.write_text(json.dumps(out,indent=2)+'\n')
    print(out['unrestricted_original_statement_finite_domain'])

if __name__=='__main__':
    main()
