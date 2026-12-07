"""Check every lower CRT progression and all sharp starting inputs for k=1,...,15."""
import argparse
import importlib.util
import json
from math import prod
from pathlib import Path


def primes_upto(bound):
    marks=bytearray(b'\1')*(bound+1)
    if bound>=0: marks[0]=0
    if bound>=1: marks[1]=0
    for q in range(2,bound+1):
        if marks[q]:
            yield q
            for j in range(q*q,bound+1,q):
                marks[j]=0


def fibonacci_shifts(bound):
    fib=[1,2]
    while fib[-1]<=bound:
        fib.append(sum(fib[-2:]))
    return sorted({a+b*b for a in fib for b in fib
                   if a+b*b<=bound and (a%2 or b%2)})


def finite_counts():
    shifts=fibonacci_shifts(1157)
    least=list(range(1158))
    for p in range(2,1158):
        if least[p]==p:
            for x in range(p*p,1158,p):
                if least[x]==x:
                    least[x]=p
    return [len({least[n-h] for h in shifts if h+3<=n and h%2!=n%2})
            for n in range(1158)]


def validate(rows, folder):
    shifts=fibonacci_shifts(max(r['upperBound'] for r in rows))
    counts=finite_counts()
    spec=importlib.util.spec_from_file_location('divisor_windows',folder/'optimal-divisor-windows.py')
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert [(r['budget'],r['parity']) for r in rows] == [(m,p) for m in range(15) for p in [0,1]]
    for r in rows:
        m,parity=r['budget'],r['parity']
        bound=r['upperBound']
        full=[h for h in shifts if h%2!=parity and h<=bound]
        assert full[-1]==bound and len(full)==r['count']+1
        assert r['requiredDistinct']==m+1
        assert r['lastFailure']==max(n for n in range(parity,1158,2) if counts[n]<m+1)
        assert r['firstUniform']==r['lastFailure']+2
        if m==0:
            assert full[:-1]==[]
            continue
        palette=dict(r['classes'])
        primes=list(primes_upto(max(palette)))
        x,period=int(r['crtRepresentative']),int(r['crtPeriod'])
        assert period==prod(primes) and x%2==parity and all(x%p==y for p,y in palette.items())
        freq={}
        for h in full[:-1]:
            prime=next(p for p in primes if (x-h)%p==0)
            assert prime in palette
            freq[prime]=freq.get(prime,0)+1
        assert sorted(freq.items())==[tuple(row) for row in r['leastFactors']]
        assert len(freq)<=m
        if m<=5:
            has_cover,_=module.compatible_cover(full,m)
            assert not has_cover
        print(m+1,parity,r['firstUniform'],bound)
    print('30 parity rows, 15 global cutoffs, all CRT assignments checked')


if __name__=='__main__':
    folder=Path(__file__).resolve().parent
    validate(json.loads((folder/'least-factor-table.json').read_text()),folder)
