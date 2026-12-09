"""Reproduce the four five-prime classifications by exact integer arithmetic.

At a genuine prime prefix the outstanding balance is C prod(p+1)=B prod(p).
For the least remaining odd prime p, p+1 is coprime to every remaining prime:
a larger odd prime is strictly greater than p+1. Hence p+1 divides B. The odd
prime factors (with multiplicity) of B are drawn from N and earlier primes.
Keep those as tokens and spend a subset together with the required power of 2.
Composite prefixes may be explored without primality tests, since only genuine
prime prefixes are needed for completeness. Every terminal is independently
checked by the original equation and exact trial division of its factors.
"""
import argparse
import json
from collections import Counter
from itertools import combinations
from math import isqrt, prod
from pathlib import Path


def exponent_limit(n, slots):
    bound = n
    for _ in range(slots):
        bound = 2 * slots * bound**2
    return (2*bound-1).bit_length()-1


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))


def weak_prime(p):
    return p >= 3 and p % 2 == 1 and (p == 3 or p % 3) and (p == 5 or p % 5)


def classify(n, k0, slots):
    assert prime(n) and n % 2
    terminal = set()
    calls = Counter()
    divisions = 0
    for a in range(k0-1, exponent_limit(n, slots) + 1):
        c = (1 << a) + 1
        def visit(prefix, twos, odd):
            nonlocal divisions
            b = (1 << twos) * prod(odd)
            calls[len(prefix)] += 1
            if b == c:
                terminal.add((a, prefix))
                return
            if b < c:
                return
            remaining = slots - len(prefix)
            if remaining == 0:
                return
            lower = max(3 if not prefix else prefix[-1]+2, (c+b-c-1)//(b-c))
            upper = remaining * b // (b-c) - 1
            if remaining == 1:
                divisions += 1
                p, r = divmod(c, b-c)
                if not r and lower <= p and weak_prime(p):
                    terminal.add((a, prefix+(p,)))
                return
            for length in range(len(odd)+1):
                for spent in combinations(range(len(odd)),length):
                    s = prod(odd[i] for i in spent)
                    other = tuple(x for i,x in enumerate(odd) if i not in spent)
                    start = max(1, ((lower+s)//s-1).bit_length())
                    end = min(twos, ((upper+1)//s).bit_length()-1)
                    for power in range(start, end+1):
                        p = (s<<power)-1
                        assert lower <= p <= upper
                        if weak_prime(p):
                            visit(prefix+(p,),twos-power,other+(p,))
        visit((),a+1-k0,(n,))
    candidates = sorted(terminal)
    for a,ps in candidates:
        assert list(ps) == sorted(set(ps))
        assert ((1 << a) + 1) * prod(p+1 for p in ps) == n * (1 << (a+1-k0)) * prod(ps)
    return {'N':n,'k0':k0,'slots':slots,'exponent_limit':exponent_limit(n,slots),'all_weak_terminals':candidates,'prime_solutions':[(a,ps) for a,ps in candidates if all(map(prime,ps))], 'calls_by_depth':[calls[i] for i in range(slots+1)],'last_factor_divisions':divisions}


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path)
    p.add_argument('--slots',type=int,default=5)
    args=p.parse_args()
    results=[classify(n,k,args.slots) for n,k in [(41,6),(53,6),(31,5),(7,3)]]
    text=json.dumps(results,indent=2)+'\n'
    if args.output: args.output.write_text(text)
    else: print(text,end='')
