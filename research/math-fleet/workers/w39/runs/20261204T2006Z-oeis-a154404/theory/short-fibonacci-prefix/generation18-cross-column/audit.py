"""Finite exact regressions for the cross-Fibonacci singular-factor proof.
These check identities and combinatorial bookkeeping, not the analytic estimates.
"""
from math import comb, isqrt
from fractions import Fraction
from collections import Counter

def prime(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n)+1))

P = [q for q in range(3, 200) if prime(q)]
fac = {q: Fraction(q-1, q-2) for q in P}
C = [1]
for t in range(1, 33):
    C.append(C[-1]*2*(2*t-1)//(t+1))
    assert C[t] == comb(2*t,t)//(t+1)
    assert (C[t] & -C[t]).bit_length()-1 == (t+1).bit_count()-1
    if t >= 2: assert C[t] >= 2*C[t-1]
F = [0,1]
for s in range(2, 11): F.append(F[-1]+F[-2])
assert len(set(F[2:])) == len(F[2:])

def product(Q):
    z = Fraction(1)
    for q in Q: z *= fac[q]
    return z

# Check the proof's small-factor inclusion on complete binary-weight strata.
checks = divisors = collisions = strata = 0
for T in (15, 23, 31):
    m = (T+1).bit_length()-1
    W = [w for w in range(2,m+2) if abs(2*w-m)<=4]
    A = [t for t in range(1,T+1) if (t+1).bit_count() in W]
    strata += len(W)
    for s in range(2,9):
        for r in range(2,9):
            if s == r: continue
            a = F[s]-F[r]
            pa = [q for q in P if a%q == 0]
            wa = product(pa)
            equal = 0
            for t in A:
                for j in A:
                    d = a+C[t]-C[j]
                    if d == 0:
                        equal += 1
                        continue
                    pd = [q for q in P if d%q == 0]
                    ex = [q for q in pd if a%q != 0]
                    miss = [q for q in P if C[t]%q != 0 or C[j]%q != 0]
                    assert set(ex) <= set(miss)
                    assert product(pd) <= wa*product(ex)
                    for Q in (3,7,19,43,97,199):
                        low = [q for q in ex if q<=Q]
                        high = [q for q in ex if q>Q]
                        assert product(ex) == product(low)*product(high)
                        assert product(low) <= product(q for q in miss if q<=Q)
                        assert product(high) <= product(q for q in P if q>Q)
                    divisors += len(ex)
                    checks += 1
            assert equal <= 1
            collisions += equal

# Independently sum the cross-column moment by target and by ordered shift pairs.
# Small test of the identity, not a new numerical search milestone.
lo,hi,K,T = 2500,5000,9,8
S = list(range(2,K+1))
A = [t for t in range(1,T+1) if C[t]%2==0]
is_p = [False,False]+[True]*(hi-1)
for q in range(2,isqrt(hi)+1):
    if is_p[q]:
        for n in range(q*q,hi+1,q): is_p[n] = False
hits = {(s,t): {n for n in range(lo,hi+1)
    if n-F[s]-C[t]>=3 and (n-F[s]-C[t])%2 and is_p[n-F[s]-C[t]]}
    for s in S for t in A}
for e in (0,1):
    N = set(range(lo+(e-lo)%2,hi+1,2))
    by_target = 0
    for n in N:
        r = [sum(n in hits[s,t] for t in A) for s in S]
        by_target += sum(r[i]*r[j] for i in range(len(S)) for j in range(len(S)) if i!=j)
    equal = unequal = 0
    for (s,t),h in hits.items():
        for (r,j),g in hits.items():
            if s==r: continue
            count = len(h & g & N)
            if F[s]+C[t] == F[r]+C[j]: equal += count
            else: unequal += count
    assert by_target == equal+unequal
    print(f'parity={e} cross_moment={by_target} equal_shift={equal} unequal_shift={unequal}')
print(f'central_strata_selections={strata} nonzero_pairs={checks} exceptional_prime_divisors={divisors} equal_shift_pairs={collisions}')
print('PASS: exact finite regression only; not an independent proof of asymptotic estimates.')
