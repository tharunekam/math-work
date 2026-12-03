"""Exhaustive MO 230767 sanity check for m=n=2. Uses Python's standard library."""
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path
import json
import sys


def mod_poly(a, b, p):
    a = list(a)
    for i in reversed(range(len(b) - 1, len(a))):
        lead = a[i]
        for j, v in enumerate(b):
            a[i - len(b) + 1 + j] = (a[i - len(b) + 1 + j] - lead * v) % p
    return tuple(a[:len(b) - 1])


def prime_factors(n):
    factors = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n != 1:
        factors.append(n)
    return factors


def field_model(p):
    # A reducible quartic has a monic linear or quadratic factor.
    divisors = [v + (1,) for deg in (1, 2) for v in product(range(p), repeat=deg)]
    for middle in product(range(p), repeat=3):
        for c in range(1, p):
            poly = (c, *middle, 1)
            if all(any(mod_poly(poly, d, p)) for d in divisors):
                return poly
    raise RuntimeError("No irreducible quartic")


def solve(p):
    poly = field_model(p)
    order = p**4 - 1
    coeffs = [tuple((a // p**i) % p for i in range(4)) for a in range(order+1)]

    def encode(a):
        return sum(v*p**i for i,v in enumerate(a))

    def multiply(a, b):
        prod = [0]*7
        for i, u in enumerate(coeffs[a]):
            if u:
                for j, v in enumerate(coeffs[b]):
                    prod[i+j] += u*v
        return encode(mod_poly(prod, poly, p))

    def power(a, e):
        val = 1
        while e:
            if e & 1:
                val = multiply(val, a)
            a = multiply(a, a)
            e //= 2
        return val

    factors = prime_factors(order)
    gen = next(a for a in range(2, order+1) if all(power(a,order//q) != 1 for q in factors))
    cycle = [1]
    for _ in range(1, order):
        cycle.append(multiply(cycle[-1],gen))
    assert multiply(cycle[-1],gen) == 1 and set(cycle) == set(range(1,order+1))
    log = {v:i for i,v in enumerate(cycle)}
    primitive = [v for i,v in enumerate(cycle) if gcd(i,order) == 1]
    primitive_exponents = {log[v] for v in primitive}
    subfield = {0} | {v for v in cycle if ((p*p-1)*log[v]) % order == 0}
    assert len(subfield) == p*p
    # Canonical basis for every W containing 1: line in K/<1> in pivot-one coordinates.
    lines = [(0,)*pivot + (1,) + suffix for pivot in range(3)
             for suffix in product(range(p), repeat=2-pivot)]
    assert len(lines) == p*p+p+1
    results = []
    hist = Counter()
    survivors = []
    for line in lines:
        u = encode((0,*line))
        space = {encode((a,*(b*t % p for t in line))) for a,b in product(range(p),repeat=2)}
        assert len(space) == p*p
        logs = [log[z] for z in space if z != 0]
        # A nonzero intersection W intersect theta W is exactly a ratio theta=w/w'.
        bad_ratio = {(a-b)%order for a in logs for b in logs} & primitive_exponents
        # Independently test rank of (1,u,theta,theta*u) using direct polynomial multiplication.
        # Expanding on the first column leaves the following 3-by-3 determinant.
        u1,u2,u3 = line
        bad_rank = set()
        for theta in primitive:
            t1,t2,t3 = coeffs[theta][1:]
            w1,w2,w3 = coeffs[multiply(theta,u)][1:]
            det = u1*(t2*w3-t3*w2) - u2*(t1*w3-t3*w1) + u3*(t1*w2-t2*w1)
            if det % p == 0:
                bad_rank.add(log[theta])
        assert bad_rank == bad_ratio
        hist[len(bad_rank)] += 1
        is_subfield = space == subfield
        row = {'u':list(coeffs[u]),'invariant_primitive_failures':len(bad_rank),
               'is_quadratic_subfield':is_subfield,
               'first_failing_primitive':(list(coeffs[cycle[min(bad_rank)]]) if bad_rank else None)}
        results.append(row)
        if not bad_rank:
            survivors.append(row)
    assert sum(r['is_quadratic_subfield'] for r in results)==1
    return {'p':p,'model_coefficients_low_first':poly,'group_order':order,
            'group_prime_factors':factors,'generator_coefficients_low_first':coeffs[gen],
            'primitive_count':len(primitive),'normalized_planes':len(lines),
            'tested_primitive_plane_pairs':len(lines)*len(primitive),
            'failing_primitive_count_histogram':dict(sorted(hist.items())),
            'survivors':survivors,'all_plane_results':results}


if __name__=='__main__':
    folder=Path(__file__).resolve().parent
    for p in map(int,sys.argv[1:] or (3,5,7)):
        data=solve(p)
        (folder/f'p{p}.json').write_text(json.dumps(data,indent=2)+'\n')
        print(json.dumps({k:v for k,v in data.items() if k!='all_plane_results'}),flush=True)
