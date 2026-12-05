"""For every prime-power component of L above gcd(L,48), remove only that component."""
import argparse
from math import gcd, isqrt, lcm
from pathlib import Path
import json


def primes(bound):
    return [p for p in range(2, bound+1) if all(p%d for d in range(2,isqrt(p)+1))]


def period(q):
    a, b, t = 0, 1, 0
    while True:
        a, b = b, (a+b) % q
        t += 1
        if (a,b) == (0,1):
            return t


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound', type=int)
    parser.add_argument('folder', type=Path)
    options = parser.parse_args()
    folder = options.folder
    folder.mkdir(exist_ok=True, parents=True)
    periods = {q:period(q) for q in primes(options.bound) if q != 2}
    L = lcm(6, *periods.values())
    divisors = {}
    for ell in primes(max(periods.values())):
        D = L
        v, allowed = L, 48
        while v % ell == 0 and allowed % ell == 0:
            v //= ell
            allowed //= ell
        while v % ell == 0:
            v //= ell
            D //= ell
        if D == L:
            continue
        assert D%6 == 0
        divisors[ell] = D
        (folder/f'{ell}.txt').write_text(''.join(f'{q} {D%t}\n' for q,t in periods.items()))
    assert divisors and gcd(*divisors.values()) == gcd(L,48)
    (folder/'plan.json').write_text(json.dumps({'bound':options.bound,'period_lcm':L,
        'steps':divisors,'step_gcd':gcd(*divisors.values())}, indent=2)+'\n')


if __name__ == '__main__':
    main()
