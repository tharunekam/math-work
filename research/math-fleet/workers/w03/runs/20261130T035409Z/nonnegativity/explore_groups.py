#!/usr/bin/env python3
"""Exact exploratory sums for A086811 nonnegativity; finite evidence only."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm, prod, factorial
import argparse
import json


@lru_cache(None)
def factor(n):
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            a = 0
            while n % p == 0:
                n //= p
                a += 1
            out.append((p,a))
        p += 1
    if n > 1:
        out.append((n,1))
    return tuple(out)


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for a in range(minimum, n+1):
        for tail in partitions(n-a, a):
            yield (a,) + tail


def partitions_exact(n, length, minimum=1):
    if length == 0:
        if n == 0:
            yield ()
        return
    if length == 1:
        if n >= minimum:
            yield (n,)
        return
    for a in range(minimum, n//length + 1):
        for tail in partitions_exact(n-a, length-1, a):
            yield (a,) + tail


def mobius(n):
    fs = factor(n)
    return 0 if any(a>1 for _,a in fs) else (-1)**len(fs)


def partition_average(parts):
    """Normalized average e_n contribution, with exact signed coefficient."""
    count = Counter(parts)
    L, G = lcm(*count), gcd(*count)
    R = L // G
    fs = factor(R)
    if any(a>1 for _,a in fs):
        return Fraction(0), (G, R, L, tuple(count))
    signs = {a:mobius(L//a) for a in count}
    repeated = [a for a in count if count[a] >= 2]
    if repeated:
        s = signs[repeated[0]]
        if any(signs[a] != s for a in repeated):
            A = 0
        else:
            A = prod(s*signs[a] for a in count if count[a] == 1)
    else:
        A = 2*prod(signs.values()) if len(count)%2 == 0 else 0
    return Fraction(A, 2*G*prod(p+1 for p,_ in fs)), (G, R, L, tuple(count))


@lru_cache(None)
def moment_local(r,p,m,s):
    numerator = p + (p-1)**r * sum(p**(t*(r-1)) for t in range(m))
    numerator += (-1)**s * (p-1)**s * p**(m*(r-1))
    return Fraction(numerator, p+1)


def moment(parts):
    """Exact normalized finite divisor moment for an even number of parts."""
    r = len(parts)
    if r%2:
        return Fraction(0)
    count = Counter(parts)
    valuations = {a:dict(factor(a)) for a in count}
    ps = set(p for fs in valuations.values() for p in fs)
    out = Fraction(1)
    for p in ps:
        m = min(fs.get(p,0) for fs in valuations.values())
        s = sum(count[a] for a in count if valuations[a].get(p,0)>m)
        out *= moment_local(r,p,m,s)
    return out


def cycle_contribution(parts):
    if len(parts)%2:
        return Fraction(0)
    count = Counter(parts)
    return moment(parts) / prod(a**r*factorial(r) for a,r in count.items())


def survey(n):
    support_groups=defaultdict(Fraction)
    lcm_groups=defaultdict(Fraction)
    gcd_groups=defaultdict(Fraction)
    quotient_groups=defaultdict(Fraction)
    cycle_groups=defaultdict(Fraction)
    total=Fraction(0)
    negparts=[]
    number=0
    for parts in partitions(n):
        number += 1
        value,(G,R,L,support)=partition_average(parts)
        total += value
        support_groups[support] += value
        lcm_groups[L] += value
        gcd_groups[G] += value
        quotient_groups[R] += value
        if value < 0 and len(negparts)<5:
            negparts.append([parts,str(value)])
        cycle_groups[len(parts)] += cycle_contribution(parts)
    assert total == sum(cycle_groups.values()), (n,total,cycle_groups)
    def negatives(data):
        return {str(k):str(v) for k,v in data.items() if v<0}
    return {
        'n':n,'partitions':number,'e_n':str(total),
        'first_negative_partitions':negparts,
        'negative_support_groups':negatives(support_groups),
        'negative_lcm_groups':negatives(lcm_groups),
        'negative_gcd_groups':negatives(gcd_groups),
        'negative_lcm_over_gcd_groups':negatives(quotient_groups),
        'cycle_groups':{str(k):str(v) for k,v in sorted(cycle_groups.items()) if k%2==0},
        'negative_cycle_groups':negatives(cycle_groups),
    }


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('indices',type=int,nargs='+')
    ap.add_argument('--out',required=True)
    args=ap.parse_args()
    summaries=[]
    for n in args.indices:
        row=survey(n)
        summaries.append(row)
        print(json.dumps({
            k:row[k] for k in ['n','partitions','e_n','negative_gcd_groups','negative_cycle_groups']
        }),flush=True)
        with open(args.out,'w') as f:
            json.dump(summaries,f,indent=2)


if __name__=='__main__':
    main()
