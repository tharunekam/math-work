"""Validate periodic counterexamples for the bounded distinct-least-factor claims."""
import json
from math import gcd, isqrt
from pathlib import Path


def primes_through(limit):
    return [p for p in range(2,limit+1) if all(p%d for d in range(2,isqrt(p)+1))]


def eligible_prefix(parity, last):
    fib=[1,2]
    while fib[-1]<=last:
        fib.append(sum(fib[-2:]))
    return sorted({a+b*b for a in fib for b in fib
                   if (a%2 or b%2) and (a+b*b)%2!=parity and a+b*b<=last})


def check(data):
    for record in data:
        parity=record['parity']
        points=eligible_prefix(parity,record['lastShift'])
        assert len(points)==record['prefix']
        x=int(record['crtRepresentative'])
        modulus=int(record['crtPeriod'])
        palette=set(p for p,_ in record['chosen'])
        prime_list=primes_through(max(palette))
        assert x%2==parity and x>points[-1]+2 and x<modulus
        product=1
        for p in prime_list:
            product*=p
        assert product==modulus
        assert [(p,x%p) for p in prime_list if p!=2]==[tuple(z) for z in record['primeClasses']]
        frequency={}
        for h in points:
            q=next(p for p in prime_list if (x-h)%p==0)
            assert q in palette
            smaller_product=1
            for p in prime_list:
                if p>=q:break
                smaller_product*=p
            assert gcd(x-h,smaller_product)==1 and modulus%smaller_product==0 and modulus%q==0
            frequency[q]=frequency.get(q,0)+1
        assert sorted(frequency.items())==[tuple(z) for z in record['leastFactorFrequencies']]
        assert len(frequency)==14
        print(parity,len(points),points[-1],len(frequency),len(str(modulus)))


if __name__=='__main__':
    check(json.loads(Path(__file__).with_name('least-factor-crt-prefixes.json').read_text()))
