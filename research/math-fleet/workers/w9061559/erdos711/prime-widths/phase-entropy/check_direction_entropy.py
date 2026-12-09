import itertools as it
import json
import math
import random
from fractions import Fraction

counts = dict(folding=0, folded_collisions=0, capacity=0, support_sets=0,
              direction_families=0, containment_bounds=0, deficient=0,
              expectation_checks=0, sample_masks=0, certificate_checks=0,
              prime_cases=0, robust_deficient=0, prime_deficient=0, failures=0)

def choose(n, k):
    return math.comb(n, k) if 0 <= k <= n else 0

def prime(n):
    return n >= 2 and all(n % i for i in range(2, math.isqrt(n)+1))

def labels(pool, k, z):
    return {d for d in pool if z % d == 0 and 1 <= z//d < k}

def candidates(T, Q, pool, k):
    out = set()
    for x, y in it.combinations(T, 2):
        delta = abs(x-y)
        out |= labels(pool, k, min(delta, Q-delta))
    return out

def parameters(P, k, primes):
    pool = tuple(d for d in range(P+1, 2*P+1) if not primes or prime(d))
    Q = 4*P*(k-1)+1
    J = max(len(labels(pool, k, z)) for z in range(1, (Q+1)//2))
    if primes:
        assert J == 1
        counts['prime_cases'] += 1
    return pool, Q, J

rng = random.Random(7119061559)
for P in (5, 7, 11, 19, 31, 53):
    for k in range(2, min(6, (P+1)//2)+1):
        if 2*(k-1) >= P:
            continue
        for primes in (False, True):
            pool, Q, J = parameters(P, k, primes)
            for d in pool:
                for a in range(1, k):
                    for x in (-10**30-7, -Q-1, -1, 0, Q-1, 10**30+17):
                        u, v = x % Q, (x+a*d) % Q
                        assert u != v
                        assert min(abs(u-v), Q-abs(u-v)) == a*d
                        assert d in candidates({u, v}, Q, pool, k)
                        counts['folding'] += 1
            for _ in range(30):
                raw = [rng.randrange(-Q, Q) + rng.randrange(-3, 4)*Q for _ in range(12)]
                raw += [raw[0]+Q]
                T = set(raw)
                R = {x % Q for x in T}
                assert len(R) < len(T)
                counts['folded_collisions'] += 1
                C = candidates(R, Q, pool, k)
                assert len(C) <= J*choose(len(R), 2)
                for x, y in it.combinations(T, 2):
                    if abs(x-y) <= (Q-1)//2:
                        assert labels(pool, k, abs(x-y)) <= C
                counts['capacity'] += 1

# Enumerate all small padded certificates, then independently count G-subsets
# containing any g-label certificate. This tests the exact finite union bound.
for P, k in ((3, 2), (5, 2), (5, 3)):
    for primes in (False, True):
        pool, Q, J = parameters(P, k, primes)
        N = len(pool)
        for t in range(2, 4):
            witnessed = {g: set() for g in range(1, N+1)}
            for T in it.combinations(range(Q), t):
                C = sorted(candidates(T, Q, pool, k))
                assert len(C) <= J*choose(t, 2)
                counts['support_sets'] += 1
                for g in range(1, len(C)+1):
                    witnessed[g].update(it.combinations(C, g))
            for g in range(1, N+1):
                for G in range(g, N+1):
                    bad = 0
                    for D in it.combinations(pool, G):
                        bad += any(E in witnessed[g] for E in it.combinations(D, g))
                        counts['direction_families'] += 1
                    rhs = choose(Q,t)*choose(J*choose(t,2),g)*choose(N-g,G-g)
                    assert bad <= rhs
                    counts['containment_bounds'] += 1

# Actual deficient integer configurations from dense supports, translated by huge
# signed offsets. Exhaustively verify the augmentation expectation and minimum.
for P, k, span, primes in ((5,2,17,False), (7,2,19,False), (9,2,23,False),
                            (5,3,25,False), (7,3,29,False), (53,2,107,False),
                            (101,2,203,False), (211,2,423,True)):
    pool, Q, J = parameters(P, k, primes)
    for _ in range(250):
        A = (set(rng.sample(range(0,82,2),6)+rng.sample(range(301,402,2),6))
             if primes else set(rng.sample(range(span), rng.randrange(4, min(12,span)+1))))
        rows = []
        for d in pool:
            options = [tuple(x+i*d for i in range(k)) for x in A
                       if all(x+i*d in A for i in range(k))]
            if options:
                rows.append(set(rng.choice(options)))
        if not rows:
            continue
        U = set.union(*rows)
        g,s = len(rows),len(U)
        for b in (1,2,3):
            if b*s >= g:
                continue
            counts['deficient'] += 1
            counts['robust_deficient'] += b>1
            counts['prime_deficient'] += primes
            assert g > b*k and g*k*(k-1) <= J*s*(s-1)
            assert J*g > b*b*k*(k-1)
            for a in range(1,k+1):
                f = Fraction(a,b*k)+2*Fraction(k-a,k)**k+a*Fraction(k-a,k)**(k-1)
                expected_numerator = 0
                best = s+2*g
                bestT = None
                sites = sorted(U)
                for mask in range(1<<s):
                    T = {x for i,x in enumerate(sites) if mask>>i & 1}
                    weight = a**len(T)*(k-a)**(s-len(T))
                    cost = len(T)+sum(max(0,2-len(T&R)) for R in rows)
                    expected_numerator += weight*cost
                    if weight and cost < best:
                        best,bestT = cost,T
                    counts['sample_masks'] += 1
                exact = Fraction(s*a,k)+g*(f-Fraction(a,b*k))
                assert Fraction(expected_numerator,k**s) == exact < g*f
                counts['expectation_checks'] += 1
                T = set(bestT)
                for R in rows:
                    need = max(0,2-len(T&R))
                    T.update(sorted(R-T)[:need])
                assert len(T) <= best <= math.floor(g*f)
                assert all(len(T&R)>=2 for R in rows)
                shift = -10**40 + 3
                R = {(x+shift)%Q for x in T}
                C = candidates(R,Q,pool,k)
                assert all(min(y-x for x,y in it.combinations(sorted(row),2)) in C for row in rows)
                counts['certificate_checks'] += 1
assert counts['deficient'] > 0 and counts['robust_deficient'] > 0 and counts['prime_deficient'] > 0 and counts['certificate_checks'] > 0
print(json.dumps(counts, sort_keys=True, indent=2))
