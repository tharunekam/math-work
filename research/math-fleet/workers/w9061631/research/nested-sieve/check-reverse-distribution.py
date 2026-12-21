"""Check finite CRT counts, probabilities and the two divisibility conditions by direct enumeration."""
from fractions import Fraction
from itertools import combinations
from math import exp, gcd, isqrt, log1p, prod
from pathlib import Path
import json

bound = 1_000_000
sieve = bytearray(b"\1") * (bound + 1)
sieve[:2] = b"\0\0"
for n in range(2, isqrt(bound) + 1):
    if sieve[n]:
        sieve[n*n::n] = b"\0" * ((bound - n*n) // n + 1)
primes = [i for i in range(2, bound + 1) if sieve[i]]
four = [q for q in primes if q > 127 and q % 4 == 3]

# Enumerate all units of the first three independent added CRT factors.
initial = four[:3]
period = prod(initial)
buckets = {q: 0 for q in initial}
buckets["none"] = 0
for a in range(period):
    if gcd(a, period) == 1:
        witness = next((q for q in initial if (a + 4) % q == 0), "none")
        buckets[witness] += 1
total = sum(buckets.values())
tail = Fraction(1)
terms = {}
for q in initial:
    mass = tail / (q-1)
    assert mass == Fraction(buckets[q], total)
    terms[q] = str(mass)
    tail -= mass
assert tail == Fraction(buckets["none"], total)

index = 0
log_tail = 0.0
cutoffs = {}
for cap in [127, 131, 139, 151, 1000, 10000, 100000, 1000000]:
    while index < len(four) and four[index] <= cap:
        log_tail += log1p(-1 / (four[index]-1))
        index += 1
    cutoffs[cap] = {"eligible_primes": index, "survival": exp(log_tail)}

# Complete local-dimension check over every unit class of an independent
# several-divisor example. A pair (a,t) corresponds to the input class and
# prime multiplier class. Distinct roots in q are verified separately below.
D = (4, 9, 14, 19)
from math import lcm
L = lcm(*D)
units = [u for u in range(L) if gcd(u,L)==1]
phi = lambda d: sum(gcd(t,d)==1 for t in range(d))
dimension = sum((Fraction(1,phi(d)) for d in D),Fraction(0))
histograms = []
for a in units:
    counts = [sum((q*a+1)%d == 0 for d in D) for q in units]
    assert Fraction(sum(counts),len(units)) == dimension
    histograms.append(tuple(counts.count(i) for i in range(len(D)+1)))
assert len(set(histograms)) == 1

# Independently test the exact finite prime predicate on actual inputs and
# each of the divisors in D. Include inputs outside the class one modulo L.
direct = 0
for p in primes:
    if p > 100000: break
    if p % 5 != 1 or gcd(p,L)!=1: continue
    for q in primes:
        if q > 191: break
        if q <= max(D) or (5*L)%q == 0: continue
        matching = []
        for d in D:
            if (q*p+1)%d == 0 and (p+d)%q == 0:
                matching.append(d)
                assert (p+d)%(5*q)==0
                direct += 1
        assert len(matching) <= 1
assert direct > 0
print(json.dumps({"four_initial":initial, "full_CRT_period":period, "reduced_classes":total,
    "assigned_classes":buckets, "exact_masses":terms, "exact_tail":str(tail),
    "thresholds":cutoffs, "reverse_test_divisors":D, "residue_period":L,
    "unit_classes":len(units), "root_dimension":str(dimension),
    "root_histogram":histograms[0], "unit_pairs_tested":len(units)**2,
    "real_prime_discharges":direct},indent=2))
