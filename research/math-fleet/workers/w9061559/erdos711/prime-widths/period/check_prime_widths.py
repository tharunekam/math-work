"""Finite tests for the prime matching model. Python standard library only."""
from fractions import Fraction
from itertools import combinations, product
from math import exp, isqrt, log, prod
import json
import random


def primes(n):
    sieve = bytearray([1]) * (n+1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p:n+1:p] = bytes((n-p*p)//p+1)
    return [p for p, flag in enumerate(sieve) if flag]


def matching(rows):
    owner = {}

    def augment(i, seen):
        for x in rows[i]:
            if x in seen:
                continue
            seen.add(x)
            if x not in owner or augment(owner[x], seen):
                owner[x] = i
                return True
        return False

    return all(augment(i, set()) for i in sorted(range(len(rows)), key=lambda i: len(rows[i])))


def pseudoforest(rows):
    edges = [(row[0], row[-1]) for row in rows]
    g = {}
    for u, v in edges:
        g.setdefault(u, []).append(v)
        g.setdefault(v, []).append(u)
    seen = set()
    for root in g:
        if root in seen:
            continue
        todo = [root]
        vertices = degree = 0
        while todo:
            x = todo.pop()
            if x in seen:
                continue
            seen.add(x)
            vertices += 1
            degree += len(g[x])
            todo.extend(g[x])
        if degree > 2*vertices:
            return False
    return True


def exhaustive():
    n = 7
    ps = primes(n)
    results = []
    for h in range(n, 2*n+1):
        matched = witness = total_collisions = 0
        for rs in product(*(range(1, p+1) for p in ps)):
            rows = [list(range(r, h+1, p)) for p, r in zip(ps, rs)]
            truncated = [row[:2] for row in rows]
            actual = matching(rows)
            certificate = pseudoforest(truncated)
            assert matching(truncated) == certificate
            assert not certificate or actual
            z = sum(len(u) == len(v) == 1 and u == v for u,v in combinations(rows, 2))
            threshold = max((r+min(p,q) for (p,r),(q,s) in combinations(zip(ps,rs), 2)
                             if r == s), default=0)
            assert (z == 0) == (h >= threshold)
            assert not z or not actual
            total_collisions += z
            matched += actual
            witness += certificate
        predicted = sum(Fraction(max(0, 2*p-h),p*q) for p,q in combinations(ps, 2))
        assert Fraction(total_collisions,prod(ps)) == predicted
        results.append(dict(width=h,matched=matched,certificate=witness,
                            collision_mean=str(predicted)))
    return dict(cutoff=n,phase_vectors_per_width=prod(ps),results=results)


def finite_sample(n, t, rng):
    scale = (n*log(n))**(2/3)
    d = int(round(t*scale))
    h = 2*n-d
    ps = [p for p in primes(n) if 2*p > h]
    trials = 1200
    total = clean = 0
    reciprocal_sum = mean = 0.0
    for p in reversed(ps):
        mean += (2*p-h)/p*reciprocal_sum
        reciprocal_sum += 1/p
    for _ in range(trials):
        counts = {}
        z = 0
        for p in ps:
            r = rng.randint(1,p)
            if r+p > h:
                z += counts.get(r, 0)
                counts[r] = counts.get(r,0)+1
        total += z
        clean += z == 0
    return dict(n=n,t=t,width=h,eligible_primes=len(ps),trials=trials,
                theoretical_finite_mean=round(mean,6),sample_mean=round(total/trials,6),
                sample_no_collision=round(clean/trials,6),
                poisson_from_finite_mean=round(exp(-mean),6),
                limiting_no_collision=round(exp(-t**3/24),6))


if __name__ == '__main__':
    rng = random.Random(71120261207)
    print(json.dumps(dict(exhaustive=exhaustive(),seed=71120261207,
                     pair_collision_samples=[finite_sample(n,t,rng)
                       for n in (10000,100000,1000000) for t in (1,2)]),indent=2))
