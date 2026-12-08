"""Verify exact locations of unrestricted maximizers, their densities and least periods.

Use 'python3 physical_starts.py'. All arithmetic uses Python's standard library.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod, gcd, isqrt
from pathlib import Path
import json

from replay import enumerate_rank

HERE = Path(__file__).resolve().parent


def crt(rows):
    a, modulus = 0, 1
    for p, r in rows:
        a += modulus * ((r - a) * pow(modulus, -1, p) % p)
        modulus *= p
    return a or modulus


@cache
def union_density(cubes):
    if not cubes:
        return Fraction()
    if () in cubes:
        return Fraction(1)
    counts = Counter(p for c in cubes for p, _ in c)
    p = max(counts, key=counts.get)
    values = {r for c in cubes for q, r in c if p == q}
    def branch(r):
        allowed = {tuple((q, v) for q, v in c if q != p)
                   for c in cubes if all(q != p or v == r for q, v in c)}
        return union_density(tuple(sorted(allowed)))
    return (sum(map(branch, values)) + (p - len(values)) * branch(None)) / p


def membership(n, cubes):
    return any(all(n % p == r for p, r in c) for c in cubes)


def check(k, seed, raw):
    rows = set()
    states, _, _, _ = enumerate_rank(k, seed, collect=rows)
    assert states == raw["phaseCount"] == len(rows)
    cubes = [tuple(map(tuple, c["fixed"])) for c in raw["cylinders"]]
    cube_sets = [set(c) for c in cubes]
    seen = {frozenset({(2, 1)} | {(p, -2*r % p) for p, r in row if p})
            for row in rows}
    assert len(set(cubes)) == len(cubes)
    assert all(frozenset(c) in seen for c in cube_sets)
    assert all(any(c <= body for c in cube_sets) for body in seen)
    assert all(not a < b and not b < a for a, b in combinations(cube_sets, 2))
    for cube, obj in zip(cubes, raw["cylinders"]):
        missing = [2*i for i in range(1, seed["width"] + 1)
                   if all((r + 2*i) % p for p, r in cube)]
        assert missing == obj["holes"] and len(missing) == k - len(cube)
        for v, w in combinations(missing, 2):
            d = abs(v-w)
            for p, _ in cube:
                while d % p == 0:
                    d //= p
            assert d == 1
    primes = sorted({p for c in cubes for p, _ in c})
    period = prod(primes)
    assert str(period) == raw["period"]
    assert union_density(tuple(sorted(cubes))) == Fraction(*map(int, raw["density"]))
    first = min(map(crt, cubes))
    assert first == int(raw["firstStart"])
    assert 2*(int(raw["firstCenter"])-first) == raw["gap"] == 2*seed["width"]+2
    witnesses = raw["essentialPrimeWitnesses"]
    assert sorted(w["prime"] for w in witnesses) == primes
    for w in witnesses:
        p = w["prime"]
        fixed = dict(cubes[w["cylinder"]])
        vector = {q: fixed.get(q, w["fill"] % q) for q in primes}
        a = crt(vector.items())
        vector[p] = w["changed"]
        b = crt(vector.items())
        assert membership(a, cubes) and not membership(b, cubes)
        assert (a-b) % (period//p) == 0 and (a-b) % p
    return len(cubes)


def check_examples_and_spectrum(rank, group, model, spectrum, certificates):
    @cache
    def prime(p):
        if p <= 100000:
            return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))
        factors = certificates[str(p)]
        assert len({q for q, _, _ in factors}) == len(factors)
        known = 1
        for raw_q, e, a in factors:
            q = int(raw_q)
            assert q < p and e > 0 and prime(q)
            known *= q ** e
            assert pow(a, p-1, p) == 1
            assert gcd(pow(a, (p-1)//q, p)-1,p) == 1
        return (p-1) % known == 0 and known**2 > p

    start = int(group["firstStart"])
    support = model["smallPrimes"] + [int(p) for _,p in model["extraPrimeByOffset"]]
    assert all((start+t) % int(p) == 0 for t,p in model["extraPrimeByOffset"])
    assert len(set(support)) == len(support) == int(rank)
    assert all(prime(p) for p in support)
    radical = prod(support)
    assert str(radical) == model["radical"]
    assert [i for i in range(group["gap"]+1) if gcd(start+i,radical)==1] == [0,group["gap"]]

    cubes = [tuple(map(tuple, c["fixed"])) for c in group["cylinders"]]
    holes = [c["holes"] for c in group["cylinders"]]
    @cache
    def partition(state):
        if not state:
            return {}
        if all(not conditions for _,conditions in state):
            d = max(len(holes[i]) for i,_ in state)
            top = [holes[i] for i,_ in state if len(holes[i]) == d]
            counts = Counter(t for h in top for t in h)
            return {(d,len(top),sum(v*v for v in counts.values())): Fraction(1)}
        frequencies = Counter(p for _,conditions in state for p,_ in conditions)
        p = max(frequencies, key=frequencies.get)
        allowed = {r for _,conditions in state for q,r in conditions if q==p}
        buckets = Counter()
        for value,weight in [(r,1) for r in allowed] + [(None,p-len(allowed))]:
            if not weight:
                continue
            child = tuple((i,tuple((q,v) for q,v in cond if q!=p)) for i,cond in state
                          if all(q!=p or v==value for q,v in cond))
            for key,mass in partition(child).items():
                buckets[key] += weight*mass/p
        return dict(buckets)
    masses = partition(tuple(enumerate(cubes)))
    predicted = {(v["degree"],v["leading"],v["variance"]): Fraction(*map(int,v["density"]))
                 for v in spectrum}
    assert masses == predicted

def main():
    seeds = json.loads((HERE/"balanced-input.json").read_text())
    data = json.loads((HERE/"physical-starts.json").read_text())
    models = json.loads((HERE/"first-witnesses.json").read_text())
    spectra = json.loads((HERE/"multiplicity-spectrum.json").read_text())
    total = 0
    for k, group in data.items():
        count = check(int(k), seeds[k], group)
        print(f"rank {k}: {count} cylinders; first start {group['firstStart']}")
        check_examples_and_spectrum(k, group, models["examples"][k], spectra[k], models["primality"])
        total += count
    assert total == 102
    print("All 102 cylinders, 14 exact densities, first starts and least periods verified.")


if __name__ == "__main__":
    main()
