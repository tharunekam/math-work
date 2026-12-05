"""Verify the integral covers, separators and fractional obstruction profiles."""
from collections import Counter
from itertools import product
from pathlib import Path
import json

def primes_to(x):
    return [p for p in range(2,x+1) if all(p%d for d in range(2,p))]

def verify_profile(primes,length,cert,depths):
    rs=cert['profile']
    assert len(rs)<len(primes) and all(0<=r<p for p,r in zip(primes,rs))
    remaining=primes[len(rs):]
    S={n for n in range(1,length+1) if all(n%p!=r for p,r in zip(primes,rs))}
    if cert['type']=='weights':
        weights=dict(cert['sites'])
        assert len(weights)==len(cert['sites']) and weights.keys()<=S
        assert all(type(w)==int and w>0 for w in weights.values())
        capacity=sum(max(sum(w for n,w in weights.items() if n%p==r)
                         for r in range(p)) for p in remaining)
        assert capacity < sum(weights.values())
        depths[len(rs)]+=1
    else:
        assert cert['type']=='fractional'
        denom=cert['denominator']
        assert type(denom)==int and denom>0
        choices={(p,r):w for p,r,w in cert['rows']}
        assert len(choices)==len(cert['rows'])
        assert all(p in remaining and 0<=r<p and type(w)==int and w>0 for (p,r),w in choices.items())
        assert all(sum(w for (q,r),w in choices.items() if q==p)<=denom for p in remaining)
        assert all(sum(w for (p,r),w in choices.items() if n%p==r)>=denom for n in S)
        nextp=remaining[0]
        assert sorted(tuple(c['profile']) for c in cert['children'])==[tuple(rs)+(r,) for r in range(nextp)]
        for c in cert['children']:
            verify_profile(primes,length,c,depths)

if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('certificates.json').read_text())
    assert list(map(int,data))==[31,37,41,43,47,53]
    for key,d in data.items():
        x=int(key)
        primes=primes_to(x)
        length=d['length']
        initial=d['profiles']
        witness={int(p):r for p,r in d['lower_witness'].items()}
        assert set(witness)==set(primes) and all(0<=r<p for p,r in witness.items())
        assert all(any(n%p==witness[p] for p in primes) for n in range(1,length))
        assert sorted(tuple(c['profile']) for c in initial)==list(product(*map(range,primes[:3])))
        depths=Counter()
        for cert in initial:
            verify_profile(primes,length,cert,depths)
        print(f'x={x}, Y={length-1}, fractional obstructions at first three primes='
              f'{sum(c["type"]=="fractional" for c in initial)}, final separators by prefix length={dict(depths)}.')
