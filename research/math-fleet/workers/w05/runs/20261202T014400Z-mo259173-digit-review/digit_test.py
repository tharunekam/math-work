"""Finite sanity checks for the digit-test alternative to the universal obstruction.
Not a proof, not a Lean check. Python standard library only.
"""
from math import comb, gcd
from itertools import combinations

primes = (2, 3, 5, 7, 11)
checks = 0
for p in primes:
    for h in range(257):
        k = 1
        # Test all nontrivial digit positions and the first zero high digit.
        while True:
            assert comb(h, k) % p == (h // k) % p, (p, h, k)
            checks += 1
            if k > h:
                break
            k *= p
print(f"Digit congruence: {checks} direct binomial tests passed")

# Verify the symmetric-sum identity independently of its proof, by actual
# enumeration of subsets for every weight in a small cube.
checks = 0
for n in range(9):
    for h in range(n + 1):
        for k in range(n + 2):
            count = sum(all(i < h for i in s) for s in combinations(range(n), k))
            assert count == comb(h, k), (n, h, k)
            checks += 1
print(f"Symmetric-sum identity: {checks} direct subset tests passed")

def powers_below_cutoff(p, cutoff):
    ks = []
    power = 1
    while power <= cutoff:
        ks.append(power)
        power *= p
    return ks, power

for m,p,q in [(6,2,3), (10,2,5), (12,2,3), (15,3,5), (18,2,3), (21,3,7), (30,2,3)]:
    assert m%p == 0 and m%q == 0 and gcd(p,q)==1
    pk,A = powers_below_cutoff(p,2*m)
    qk,B = powers_below_cutoff(q,2*m)
    n=(m-1)*(sum(pk)+sum(qk))+1
    assert n < A*B
    zeros=[]
    for h in range(n+1):
        # Use actual integer binomials and the actual Z/mZ scalar residues;
        # do not substitute the digit theorem into the witness evaluation.
        if all((m//r * comb(h,k))%m == 0 for r,ks in ((p,pk),(q,qk)) for k in ks):
            zeros.append(h)
    assert zeros == [0], (m,n,zeros)
    print(f"m={m:2d}, p={p}, q={q}, A={A:3d}, B={B:3d}, n={n:5d}, equations={len(pk)+len(qk)}: checked {n+1} weights; only zero is 0")
