"""Verify all integer-jet contact certificates for length-five projected lines."""

from fractions import Fraction
from itertools import product
from math import comb, lcm
from pathlib import Path
import json

F = [0, 4, 0, -5, 0, 1]
RATIOS = [(1,2),(1,3),(1,4),(1,6),(1,12),(2,3),(3,4)]
COORDS = range(-2,3)
SHIFTS = [-4,-3,-2,-1,1,2,3,4]
MONS = [(i,j) for j in range(5) for i in range(11-j)]


def translated_f(c):
    return [sum(F[i]*comb(i,j)*c**(i-j) for i in range(j,6)) for j in range(6)]


def value(p, x):
    return sum(coef*x**i for i,coef in enumerate(p))


def divide_linear(p, c):
    q = [0]*(len(p)-1)
    for i in range(len(q)-1,-1,-1):
        q[i] = p[i+1] + (c*q[i+1] if i+1 < len(q) else 0)
    assert p[0] == -c*q[0]
    return q


def verify_jet(a,b,c,d,order,coeffs):
    # Divide G(c+t,d+w) by aF(d+w)-bF(c+t) in total degrees < order.
    data = {}
    for (i,j),coef in zip(MONS,coeffs):
        if coef == 0:
            continue
        for u in range(i+1):
            for v in range(j+1):
                term = coef*comb(i,u)*comb(j,v)*c**(i-u)*d**(j-v)
                data[u,v] = data.get((u,v),0) + term
    divisor = {(0,v):a*f for v,f in enumerate(translated_f(d)) if f}
    divisor.update({(u,0):-b*f for u,f in enumerate(translated_f(c)) if f})
    assert (0,0) not in divisor
    den = 1
    for degree in range(order):
        for v in range(degree,0,-1):
            u = degree-v
            if not data.get((u,v)):
                continue
            quotient = Fraction(data[u,v],divisor[0,1])
            den = lcm(den,quotient.denominator)
            for (i,j),coef in divisor.items():
                if u+i+v-1+j < order:
                    pos = (u+i,v-1+j)
                    data[pos] = data.get(pos,0) - quotient*coef
            assert not data[u,v]
        assert not data.get((degree,0))
    return den


def prime_bases(n):
    prime = 2
    out = set()
    while prime*prime <= n:
        if n%prime == 0:
            out.add(prime)
            while n%prime == 0:
                n //= prime
        prime += 1
    if n > 1:
        out.add(n)
    return out


def max_match(support):
    # Each returned matched site gets one of its permitted prime bases.
    owners = {}
    def visit(site, seen):
        for p in sorted(support[site]-seen):
            seen.add(p)
            if p not in owners or visit(owners[p],seen):
                owners[p] = site
                return True
        return False
    for site in support:
        visit(site,set())
    # A matching is a lower bound; the checked vertex cover proves the upper bound.
    pairs = {site:p for p,site in owners.items()}
    seen_sites = set(support) - set(pairs)
    seen_primes = set()
    queue = list(seen_sites)
    while queue:
        site = queue.pop()
        for p in support[site] - seen_primes:
            if p == pairs.get(site):
                continue
            seen_primes.add(p)
            assert p in owners
            if owners[p] not in seen_sites:
                seen_sites.add(owners[p])
                queue.append(owners[p])
    covered_sites = set(support) - seen_sites
    assert all(site in covered_sites or p in seen_primes for site in support for p in support[site])
    assert len(covered_sites) + len(seen_primes) == len(owners)
    return {'size':len(owners),'sites':sorted(covered_sites),'primes':sorted(seen_primes)}


def main():
    data = [json.loads(line) for line in Path(__file__).with_name('auxiliaries.jsonl').read_text().splitlines()]
    aux = {(a,b,sign,s):v for a,b,sign,s,v in data}
    assert len(aux) == len(data) == 108
    maximum = {'coefficient_digits':0,'nonvanishing_digits':0,'loss_digits':0,'owner_base_exclusion_digits':0}
    skipped = []
    jets = 0
    by_ratio = {}
    for a,b in RATIOS:
        owner_bound = 1
        original_support = {}
        opposite_support = {}
        for sign,s in product((-1,1),SHIFTS):
            pol = [a*sign**i*u-b*F[i] for i,u in enumerate(translated_f(-s))]
            nodes = []
            for c in COORDS:
                d = sign*c-s
                if d in COORDS:
                    mult = 0
                    while len(pol)>1 and value(pol,c) == 0:
                        pol = divide_linear(pol,c)
                        mult += 1
                    assert 1 <= mult <= 2
                    nodes.append((c,d,mult))
            if len(pol) == 1:
                assert (a,b,sign,s) not in aux
                skipped.append([a,b,sign,s])
                continue
            assert pol[-1] != 0 and all(value(pol,c) for c in COORDS)
            coeffs = aux[a,b,sign,s]
            assert len(coeffs) == 45 and all(type(x)==int for x in coeffs)
            height = max(map(abs,coeffs))
            assert height > 0
            jet_den = 1
            for c,d,mult in nodes:
                jet_den = lcm(jet_den,verify_jet(a,b,c,d,11*mult,coeffs))
                jets += 1
            # Rational intersections have x=(s-t)/(2*sign).
            degree = len(pol)-1
            crossing = [abs(sum(v*(sign*(s-t))**i*2**(degree-i) for i,v in enumerate(pol))) for t in range(-4,5)]
            assert all(crossing)
            node_values = [abs(value(pol,c)) for c in COORDS]
            owner_bound = lcm(owner_bound,*node_values)
            norm_cutoff = 1680*a**20*80**4*height**5
            loss = 360**11 * lcm(*crossing)**11 * 60**44 * jet_den * 720 * height
            maximum['coefficient_digits'] = max(maximum['coefficient_digits'],len(str(height)))
            maximum['nonvanishing_digits'] = max(maximum['nonvanishing_digits'],len(str(norm_cutoff)))
            maximum['loss_digits'] = max(maximum['loss_digits'],len(str(loss)))
            # Sizes of individual constants are small, so trial divide before union.
            original_support[sign,s] = set.union(*(prime_bases(v) for v in node_values))
            opposite_support[sign,s] = set.union(*(prime_bases(v) for v in crossing))
        maximum['owner_base_exclusion_digits'] = max(maximum['owner_base_exclusion_digits'],len(str(owner_bound)))
        by_ratio[f'{b}/{a}'] = {'sites':len(original_support),
            'possible_original_base_matching':max_match(original_support),
            'possible_opposite_base_matching':max_match(opposite_support)}
    assert maximum['nonvanishing_digits'] <= 2000
    assert maximum['loss_digits'] < 2000
    assert maximum['owner_base_exclusion_digits'] <= 167
    assert skipped == [[1,4,-1,-1],[1,4,-1,1],[2,3,-1,-1],[2,3,-1,1]]
    print(json.dumps({'auxiliaries':len(data),'jet_identities':jets,'digits':maximum,'fully_tangent_lines':skipped,
        'uniform_excess_power_of_ten':(2000-maximum['loss_digits'])//11,'by_ratio':by_ratio},indent=2,sort_keys=True))


if __name__=='__main__':
    main()
