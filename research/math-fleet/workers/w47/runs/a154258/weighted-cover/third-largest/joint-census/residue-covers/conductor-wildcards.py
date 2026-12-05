"""Certify finite conductor exclusions without large cofactor primality assumptions."""
from argparse import ArgumentParser
from functools import lru_cache
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import json
import random
import sys

HERE = Path(__file__).resolve().parent
LIMIT = 10**6
sys.set_int_max_str_digits(0)


@lru_cache(None)
def fibonacci_pair(n):
    if not n:
        return 0, 1
    a, b = fibonacci_pair(n // 2)
    c, d = a * (2*b - a), a*a + b*b
    return (d, c+d) if n % 2 else (c, d)


def sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for q in range(2, isqrt(limit) + 1):
        if prime[q]:
            prime[q*q::q] = bytes((limit - q*q)//q + 1)
    return [p for p, marked in enumerate(prime) if marked]


def maximal_conductors(rank, primes):
    odd_primes = [p for p in primes if 3 <= p <= 2*rank+1]
    conductors = set()
    def collect(m, budget, i):
        if i == len(odd_primes):
            conductors.add(m)
            return
        p = odd_primes[i]
        while budget >= 0:
            collect(m, budget, i+1)
            m *= p
            budget -= (p-1)//2
    collect(1, rank-1, 0)
    for v in range(1, rank+1):
        collect(2**v, rank-v, 0)
    return sorted(m for m in conductors if not any(t>m and t%m==0 for t in conductors))


def factor_small(rank, hints):
    primes = sieve(LIMIT)
    extras = sorted(set(hints))
    assert all(LIMIT < p <= LIMIT**2 and all(p%q for q in primes if q*q <= p) for p in extras)
    cases = {}
    unknown = 1
    for m in maximal_conductors(rank, primes):
        a,b = fibonacci_pair(6*m)
        rem = gcd(a,b-1)
        pool = []
        for p in primes + extras:
            if rem % p:
                continue
            if p != 2:
                pool.append(p)
            while rem % p == 0:
                rem //= p
        # Every remaining prime is >= LIMIT+1. Bound the count by exact powers.
        q = 0
        bound = rem
        while bound > LIMIT:
            q += 1
            bound //= LIMIT+1
        assert (LIMIT+1)**q <= rem < (LIMIT+1)**(q+1)
        cases[str(m)] = {'ps':pool, 'quota':q, 'rem':str(rem)}
        unknown = lcm(unknown,rem)
    return cases, unknown


def separates(value, old, unknown):
    # gcd of a product with unknown is one exactly when every difference is a unit.
    for i in range(0,len(old),40):
        if gcd(unknown,prod(value-other for other in old[i:i+40])) != 1:
            return False
    return True


def data(path, value):
    path.write_text(json.dumps(value, separators=(',',':'))+'\n')


def build_points(parity, count, max_index, generator, unknown):
    vals, points, seen = [], [], set()
    attempted = 0
    while len(points) < count:
        attempted += 1
        if attempted > 5_000_000:
            raise ValueError('sample exhausted, increase the maximum input index')
        s, t = generator.randint(2,max_index), generator.randint(2,max_index)
        a, b = s%3 != 0, t%3 != 0
        if not (a or b) or (int(a)+int(b))%2 == parity:
            continue
        value = fibonacci_pair(s)[0] + fibonacci_pair(t)[0]**2
        if value in seen:
            continue
        seen.add(value)
        if separates(value, vals, unknown):
            vals.append(value)
            points.append([s,t])
    return {'N':len(points),'max_index':max_index,'examined':len(seen),
            'collision_rejections':len(seen)-len(points),'points':points}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--rank', type=int, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--sample', type=int, default=2048)
    parser.add_argument('--max-index', type=int, default=180)
    parser.add_argument('--existing-points', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    cases, unknown = factor_small(args.rank, json.loads((HERE/'trial-hints.json').read_text()))
    data(args.output/'cases.json', cases)
    print('conductors',len(cases),'unknown bits',unknown.bit_length(),
          'largest quota',max(x['quota'] for x in cases.values()),flush=True)
    rng = random.Random(717164)
    for parity in [0,1]:
        fname = f'points-{parity}.json'
        if args.existing_points:
            payload = json.loads((args.existing_points/fname).read_text())
            vals = []
            for s,t in payload['points']:
                assert s>=2 and t>=2 and (s%3!=0 or t%3!=0)
                assert (int(s%3!=0)+int(t%3!=0))%2 != parity
                value = fibonacci_pair(s)[0]+fibonacci_pair(t)[0]**2
                assert separates(value,vals,unknown)
                vals.append(value)
            assert len(vals)==args.sample==payload['N']
        else:
            payload = build_points(parity,args.sample,args.max_index,rng,unknown)
        data(args.output/fname,payload)
        print('parity',parity,'pair count',payload['N'],'separation checked',flush=True)


if __name__ == '__main__':
    main()
