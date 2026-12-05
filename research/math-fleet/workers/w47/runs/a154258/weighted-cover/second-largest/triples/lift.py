"""Exact union bound over a two-dimensional lift for three consecutive shifts."""
import argparse
import json
from fractions import Fraction
from math import gcd
from pathlib import Path
from plan import primes


def cycle(p):
    a, b, values = 0, 1, []
    while not values or (a,b)!=(0,1):
        values.append(a)
        a, b = b, (a+b)%p
    return values


def peak(p, f, stride):
    T = len(f)
    g = gcd(T, stride)
    d = T // g
    max_hits = 0
    for s0 in range(g):
        for t0 in range(g):
            counts = [0]*p
            for s in range(s0, T, g):
                distinct_first = {f[(s+k*stride)%T] for k in range(3)}
                for t in range(t0, T, g):
                    square = f[t]**2 % p
                    for linear in distinct_first:
                        residue = (linear+square)%p
                        counts[residue] += 1
            max_hits = max(max_hits,max(counts))
    return Fraction(max_hits,d*d)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('plan',type=Path)
    parser.add_argument('output',type=Path)
    args = parser.parse_args()
    plan = json.loads(args.plan.read_text())
    cycles = {p:cycle(p) for p in primes(plan['bound']) if p!=2}
    records = []
    for factor, stride in plan['steps'].items():
        costs = {p:peak(p,f,stride) for p,f in cycles.items() if stride%len(f)}
        total = sum(costs.values(),Fraction(0))
        record = {'ell':int(factor),'stride':stride,'sum':str(total),'passes':total<1,
                  'prime_costs':{str(p):str(c) for p,c in costs.items()}}
        records.append(record)
        print(f'{factor}: {total} {total<1}',flush=True)
    args.output.write_text(json.dumps(records,indent=2)+'\n')


if __name__ == '__main__':
    main()
