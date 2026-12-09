from collections import Counter
from math import gcd, lcm
from random import Random


def cycle(p):
    a, b, values = 0, 1, []
    while True:
        values.append(a)
        a, b = b, (a+b) % p
        if (a, b) == (0, 1):
            return values


def primes(n):
    return [p for p in range(3, n+1, 2)
            if all(p % d for d in range(2, int(p**0.5)+1))]


P = primes(101)
F = {p: cycle(p) for p in P}
Z = {p: (F[p][1:]+[0]).index(0)+1 for p in P}
for p in P:
    assert all((v == 0) == (i % Z[p] == 0) for i, v in enumerate(F[p]))
    if Z[p] % 2:
        assert len(F[p]) == 4*Z[p]


def q(p, a):
    return Z[p] if a == 0 else len(F[p])


def hit(p, a, s):
    return F[p][s % len(F[p])] == a


rng = Random(39126)
checks = Counter()
for case in range(1600):
    S = {p: rng.choice([0, rng.randrange(p)]) for p in rng.sample(P, rng.randrange(1, 9))}
    while S:
        T = lcm(6, *(q(p, a) for p, a in S.items()))
        moves = []
        for ell in primes(2*101) + [2]:
            if T % ell or (T//ell) % 6:
                continue
            L = T//ell
            G = {p: a for p, a in S.items() if L % q(p, a)}
            if not G:
                continue
            h = sum(1 if ell == 2 or a == 0 else 2 for a in G.values())
            if h >= ell:
                continue
            moves.append((ell, L, G, h))
        if not moves:
            break
        ell, L, G, h = rng.choice(moves)
        rem = {p: a for p, a in S.items() if p not in G}
        # Sample arbitrary lift cosets, independent of any target parity.
        for s in range(L) if L <= 12 else [rng.randrange(L) for _ in range(12)]:
            rows = [s+j*L for j in range(ell)]
            for p, a in G.items():
                assert sum(hit(p, a, i) for i in rows) <= (1 if ell == 2 or a == 0 else 2)
            assert sum(not any(hit(p, a, i) for p, a in G.items()) for i in rows) >= ell-h
            for p, a in rem.items():
                assert all(hit(p, a, i) == hit(p, a, s) for i in rows)
            checks['cosets'] += 1
        # Where feasible, count the complete good-index densities for each parity.
        if T <= 6000:
            for parity in [0, 1]:
                eligible = lambda i: (i % 3 != 0) == parity
                good = lambda A, i: sum(hit(p, a, i) for p, a in A.items()) <= 2
                before = sum(eligible(i) and good(rem, i) for i in range(L))
                after = sum(eligible(i) and good(S, i) for i in range(T))
                assert after >= (ell-h)*before
                checks['full_density_checks'] += 1
        checks[f'peels_ell_{ell}'] += 1
        S = rem
print(dict(sorted(checks.items())))
