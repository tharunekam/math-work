#!/usr/bin/env python3
"""Reproduce published examples of Sun A304081 / equivalent A304122.

This is finite independent verification, not a proof or counterexample search.
Primality and squarefreeness use exhaustive trial division by a sieve containing
every prime through sqrt(maximum input). No probable-prime verdict is used.
"""
import argparse
import hashlib
import json
from math import isqrt, prod
from pathlib import Path

def sieve(limit):
    a = bytearray(b'\x01') * (limit + 1)
    a[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if a[p]:
            a[p*p:limit+1:p] = b'\x00' * ((limit-p*p)//p+1)
    return [i for i in range(2, limit + 1) if a[i]]

def factor(n, primes):
    original = n
    factors = []
    for q in primes:
        if q*q > n:
            break
        if n % q == 0:
            e = 0
            while n % q == 0:
                n //= q
                e += 1
            factors.append((q,e))
    if n > 1:
        factors.append((n,1))
    assert prod(q**e for q,e in factors) == original
    return factors

def prime(n, primes):
    """Exact when primes contains all primes up through sqrt(n), as run ensures."""
    if n < 2:
        return False
    for q in primes:
        if q*q > n:
            return True
        if n % q == 0:
            return False
    return True

def original(n, primes):
    """All k,m>=0 with s=2^k+(1+n%2)5^m<=n-3."""
    reps, checked, squarefree = [], 0, 0
    a, k, coefficient = 1, 0, 1+n%2
    while a+coefficient <= n-3:
        b, m = 1, 0
        while a+coefficient*b <= n-3:
            s = a+coefficient*b
            p = n-s
            checked += 1
            fs = factor(s, primes)
            if all(e == 1 for _,e in fs):
                squarefree += 1
                if p % 2 == 1 and prime(p, primes):
                    reps.append({'p':p,'k':k,'m':m,'s':s,'s_factorization':fs})
            b *= 5
            m += 1
        a *= 2
        k += 1
    return {'exponent_pairs_checked':checked,'squarefree_shifts':squarefree,'representations':reps}

def registered(n, primes):
    """Independent bounded enumeration of k>=1,m>=0 for t=2^k+5^m."""
    reps = []
    coefficient = 1 if n%2==0 else 2
    for k in range(1,n.bit_length()+1):
        m = 0
        while coefficient*(2**k+5**m) < n:
            t = 2**k+5**m
            p = n-coefficient*t
            if prime(p, primes):
                factors = factor(t, primes)
                if all(e==1 for _,e in factors):
                    reps.append({'p':p,'k':k,'m':m,'t':t,'t_factorization':factors})
            m += 1
    return reps

def run(values):
    primes = sieve(isqrt(max(values))+1)
    results = []
    for n in values:
        a = original(n, primes)
        b = registered(n, primes)
        original_witnesses = {(x['p'],x['s']) for x in a['representations']}
        registered_witnesses = {(x['p'],(1 if n%2==0 else 2)*x['t']) for x in b}
        assert original_witnesses == registered_witnesses
        expected = {9574899:1,6447154629:2}.get(n)
        if expected is not None:
            assert len(a['representations']) == expected, (n,len(a['representations']))
        results.append({'n':n,'original':a,'registered_representations':b,
                        'formulations_agree':True,'published_count':expected})
    return {'scope':'Finite verification of published examples only; no conjecture solution',
            'source_urls':['https://oeis.org/A304081','https://oeis.org/A304122',
                'https://mathoverflow.net/questions/300576'],
            'method':'Complete trial division; sieve includes every prime through sqrt(max input)',
            'sieve_limit':isqrt(max(values))+1,'prime_count':len(primes),
            'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'results':results}

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    report=run([9574899,6447154629,20000000001])
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'output':str(args.output),'checks':[{'n':r['n'],
        'representations':len(r['original']['representations']),
        'original_pairs':r['original']['exponent_pairs_checked'],
        'formulations_agree':r['formulations_agree']} for r in report['results']]},indent=2))
