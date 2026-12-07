"""Screen smooth joint periods by useful conditional prime mass.
The prime pool is bounded by PRIME_LIMIT. A mass above one is only a search criterion.
All shortlisted masses are recomputed as exact rational numbers.
"""
import itertools
import json
import math
from collections import defaultdict
from fractions import Fraction

PRIME_LIMIT = 400000
PERIOD_LIMIT = 250000000
smallest = list(range(PRIME_LIMIT + 1))
for q in range(2, math.isqrt(PRIME_LIMIT) + 1):
    if smallest[q] == q:
        for j in range(q*q, PRIME_LIMIT + 1, q):
            if smallest[j] == j:
                smallest[j] = q

def prime_factors(n):
    out = []
    while n > 1:
        q = smallest[n]
        out.append(q)
        while n % q == 0:
            n //= q
    return out

def order(a, p, factors):
    e = p-1
    for q in factors:
        while e % q == 0 and pow(a, e//q, p) == 1:
            e //= q
    return e

def make_pool():
    pool = defaultdict(list)
    cut = [u for u in range(12) if u % 3 and u % 4]
    for p in range(11, PRIME_LIMIT + 1):
        if smallest[p] != p:
            continue
        factors = prime_factors(p-1)
        e = math.lcm(order(2,p,factors), order(3,p,factors))
        idx = e // order(6,p,factors)
        d = math.gcd(idx,12)
        copies = max(sum(u % d == r for u in cut) for r in range(d))
        value = Fraction(d * copies, 6 * e)
        seventh = Fraction(1)
        if e % 7 == 0:
            seventh = Fraction(7,8) if (p-1)//e % 7 else Fraction(49,48)
        pool[e].append((p,value,value*seventh))
    return pool

def main():
    pool = make_pool()
    scores = {e: (sum(float(a) for _,a,b in rows),sum(float(b) for _,a,b in rows))
              for e,rows in pool.items()}
    candidates = []
    maxima = (8,5,3,2,1,1,1,1,1)
    basis = (2,3,5,7,11,13,17,19,23)
    def walk(i, t, divisors):
        if i == len(basis):
            if t % 12:
                return
            a=b=0.
            for d in divisors:
                row = scores.get(d)
                if row:
                    a += row[0]
                    b += row[1]
            if max(a,b) >= 0.999999999:
                candidates.append((t,a,b))
            return
        q=basis[i]; ds=divisors.copy(); power=1
        for j in range(maxima[i]+1):
            if j and t*power>PERIOD_LIMIT:
                break
            if j:
                ds.extend(d*power for d in divisors)
            walk(i+1,t*power,ds)
            power*=q
    walk(0,1,[1])
    pure = sorted(x for x in candidates if x[1] >= 1-1e-12)[:12]
    seven = sorted(x for x in candidates if x[2] >= 1-1e-12)[:12]
    retained = sorted(set([x[0] for x in pure+seven]))
    results=[]
    for t in retained:
        active = [r for e,rs in pool.items() if t % e == 0 for r in rs]
        a=sum((v for _,v,b in active),Fraction())
        b=sum((v for _,a,v in active),Fraction())
        results.append(dict(period=t,primes_bounded_pool=len(active)+2,pure_cut_mass=str(a),
                            seventh_power_cut_mass=str(b),pure_at_least_one=a>=1,
                            seventh_at_least_one=b>=1))
    print(json.dumps(dict(prime_sieve_limit=PRIME_LIMIT,period_limit=PERIOD_LIMIT,basis=basis,
        maximum_exponents=maxima,eligible_candidates=len(candidates),
        smallest_pure=[p[0] for p in pure],smallest_seventh=[p[0] for p in seven],
        shortlisted_exact=results),indent=2))
if __name__ == '__main__':
    main()
