"""Solve the exact two-terminal-prime equation by factoring its shifted product."""
import argparse
import json
from math import prod
from pathlib import Path
from sympy import divisors, factorint, isprime
from verify_composites import encoded_factorization


def prefixes(limit):
    for a in range(3, limit+1, 2):
        if a % 5:
            factors = encoded_factorization(a)
            c = int("".join(map(str, factors)))
            if 100*c < a < 10000*(c+1):
                yield a, c, factors[-2]


def run(a, c, last, jmax, lmax):
    from itertools import product
    tested = completed = congruences = checked = 0
    matches = []
    for j in range(1, jmax+1):
        for length in range(j, lmax+1):
            y = 10**length
            k = a*(100*c*10**j*y + 10*y + 1) + 1000*y
            fac = factorint(k, limit=100000)
            assert prod(int(p)**e for p,e in fac.items())==k
            tested += 1
            completed += all(p < 2**64 and isprime(p) for p in fac)
            for pieces in product(*[[int(p)**i for i in range(e+1)] for p,e in fac.items()]):
                d = prod(pieces)
                if (d+10) % a: continue
                r = (d+10)//a
                if not 10**(j-1) <= r < 10**j or not r > last: continue
                congruences += 1
                v, rem = divmod(k//d+100*y, a)
                if rem or not r<v or not y//10<=v<y: continue
                assert a*r*v == int(f"{c}{r}1{v}1")
                checked += 1
                if isprime(r) and isprime(v):
                    matches.append([r,v,a*r*v])
    return {"prefix":a,"encoding":c,"previous_greatest_prime":last,
            "width_pairs":tested,"factorizations_certified_under_64_bits":completed,
            "first_factor_congruences":congruences,"integer_solutions":checked,
            "fixed_point_candidates":matches}


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--prefix-limit",type=int,default=100000)
    ap.add_argument("--r-digits",type=int,default=10)
    ap.add_argument("--q-digits",type=int,default=16)
    ap.add_argument("--output",type=Path,required=True)
    opt=ap.parse_args()
    done=set()
    if opt.output.exists():
        done={json.loads(line)["prefix"] for line in opt.output.read_text().splitlines()}
    with opt.output.open("a",buffering=1) as out:
        for a,c,last in prefixes(opt.prefix_limit):
            if a not in done:
                print(json.dumps(run(a,c,last,opt.r_digits,opt.q_digits),sort_keys=True),file=out)
if __name__=="__main__":
    main()
