"""Greedy lift of triple families while preserving every prime left in the core."""
import argparse
import json
import ctypes
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
from functools import lru_cache
from plan import primes
from lift import cycle


library = None


@lru_cache(maxsize=None)
def cost(p, quotient, shift):
    f = cycle(p)
    n = len(f)
    g = n//quotient
    if library is not None:
        values = (ctypes.c_int * n)(*f)
        best = library.triple_peak(values, n, p, g, shift)
        if not 0 < best <= quotient**2:
            raise ValueError((p, g, best))
        return Fraction(best, quotient**2)
    max_hits = 0
    for s0 in range(g):
        for t0 in range(g):
            counts = [0]*p
            for s in range(s0,n,g):
                first = {f[(s+k*shift)%n] for k in range(3)}
                for t in range(t0,n,g):
                    square = f[t]**2 % p
                    for a in first:
                        counts[(a+square)%p] += 1
            max_hits = max(max_hits,max(counts))
    return Fraction(max_hits,quotient*quotient)


def plan(family, periods):
    rem = set(periods)
    steps = []
    while True:
        L = lcm(6,*(periods[p] for p in rem))
        groups = {frozenset([p]) for p in rem}
        for ell in primes(max(periods.values())):
            reduced = L
            while reduced%ell == 0:
                reduced //= ell
                group = frozenset(p for p in rem if reduced%periods[p])
                if group:
                    groups.add(group)
        winner = None
        for group in sorted(groups,key=lambda g:(-len(g),sorted(g))):
            outside = lcm(6,*(periods[p] for p in rem-group))
            costs = {}
            total = Fraction(0)
            for p in sorted(group):
                T = periods[p]
                quotient = T//gcd(outside,T)
                if quotient == 1:
                    break
                costs[p] = cost(p,quotient,family%T)
                total += costs[p]
                if total>=1:
                    break
            else:
                winner = (group,{str(p):str(c) for p,c in costs.items()},total)
                break
        if not winner:
            return {'steps':steps,'core':sorted(rem)}
        group, costs, total = winner
        rem -= group
        steps.append({'removed':sorted(group),'costs':costs,'sum':str(total)})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('plan',type=Path)
    parser.add_argument('folder',type=Path)
    parser.add_argument('--library',type=Path)
    args = parser.parse_args()
    global library
    if args.library:
        library = ctypes.CDLL(str(args.library.resolve()))
        library.triple_peak.argtypes = [ctypes.POINTER(ctypes.c_int)] + [ctypes.c_int]*4
    spec = json.loads(args.plan.read_text())
    args.folder.mkdir(exist_ok=True,parents=True)
    periods = {p:len(cycle(p)) for p in primes(spec['bound']) if p!=2}
    for key, family in spec['steps'].items():
        result = plan(family,periods)
        (args.folder/f'{key}.json').write_text(json.dumps(result,indent=2)+'\n')
        (args.folder/f'{key}.txt').write_text(''.join(f'{p} {family%periods[p]}\n' for p in result['core']))
        print(key,len(result['core']),flush=True)


if __name__=='__main__':
    main()
