# Erdős 470(ii), primitive weird numbers

The exact target is `Set.Infinite Erdos470.PrimitiveWeird`. The research skeleton contains one open root proof. Only a passing official checker on the exact original statement qualifies for submission.

The complete floor-family classification was checked against the canonical R2 criterion. With the positive even denominator and range in `W92.FloorPrime.primitiveWeird_iff_prime_floor`, the constructed number is primitive weird exactly when its floor partner is prime. Every composite partner gives an explicit pseudoperfectness theorem. All seven declarations in the combined source passed the pinned Lean checker with zero warnings or errors. See [the combined source](../verification/sources/FloorClassification.lean) and [the checker run](https://github.com/tharunekam/math-work/actions/runs/47491114770).

## Filed reductions and remaining mathematical work

The pinned upstream snapshot is `ab2cc0806bb982e6b8a0704a38fea3a2556dd2dc`. Reductions R1, R2 and R3 give sufficient prime configurations and turn unbounded exponents into infinitude. The first reduction uses Melfi's near-dyadic prime criterion. The published infinitude theorem assumes a uniform short-prime-gap bound. An almost-everywhere estimate alone allows all dyadic centers to be exceptional.

R2 admits a useful change of variables for measuring the prime-distribution obstacle. Put `t = 2^(k+1)`, `s = t-1`, and `u = p-s` where `p>t`. In the integers the abundance is

```text
A = s*(p+1)*(q+1) - t*p*q = s*(p+1) - u*q.
```

Thus `0 < A < q` gives precisely `s*(p+1)/(u+1) < q < s*(p+1)/u` using rational bounds. Since `A ≡ -u*(q+1) mod p` and `t=p-u+1`, the condition `A mod p ≥ t` says exactly that some multiple `j*p` lies strictly between `u*q` and `u*(q+1)`. Equivalently, `q=floor(j*p/u)` with `u∤j*p`. The desired unbounded existence of **primes** in these sparse sets remains open here. Check pending reductions #190309 and #181558 for prior versions before considering any submission. Credit for R2 belongs to OrangeHeadz.

## Eligibility and prize provenance

The original theorem file was absent from canonical main at selection. The filing audit recorded 59,345 distinct pull requests. It checked the exact path in 173 family-shortlisted pull-request head trees and all 154 distinct closing fork heads, representing 157 branches, and found zero matches. Other pull requests received a metadata review. The GitHub runner received HTTP 403 on its final request to Left to Solve. A separate live Brave read of the official exact-path index with `by=tharunekam` returned an empty `earliest` object as of 2026-12-05T06:29:22.654Z. See [the filing receipt](../receipts/filing-47487904383/filing-receipt.json).

Erdős Problems attributes the $10 offer to the odd weird number question, part (i). The shared Left to Solve badge does not establish a prize for part (ii). See https://www.erdosproblems.com/latex/470 and Melfi, Journal of Number Theory 147 (2015), 508–514.

## A deficient prefix that cannot be completed with one prime

For $m=4{,}237{,}970=2·5·11·59·653$, no prime $p$ gives a weird number $mp$. This disproves a possible induction that tries to finish every such prefix by adjoining one prime. It leaves constructions with additional factors open.

The sum of all divisors of $m$ is 8,475,840. For $p$ coprime to $m$, the divisor-sum excess $σ(mp)-2mp$ is $e=8{,}475{,}840-100p$. Each divisor of $m$ is a proper divisor of $mp$. A subset of the proper divisors of $mp$ summing to $e$ has a complement summing to $mp$, which proves pseudoperfectness. For positive excess, subset sums of the divisors of $m$ cover every integer index $p$ in this test except 21,189, 42,379 and 63,569. In each exception, $e-p$ is a subset sum and $p$ is a separate proper divisor when $p$ is prime and coprime to $m$. If $p$ divides $m$, use its exponent two in $mp$ to calculate the excess separately.

The following exact integer computation reproduces the claim. Each interval represents all integers between its endpoints. Starting from the singleton zero, adjoining each divisor takes the union of the old intervals and their translates by that divisor.

```python
from math import isqrt

m = 4_237_970
divisors = set()
for d in range(1, isqrt(m) + 1):
    if m % d == 0:
        divisors.update((d, m // d))

intervals = [(0, 0)]
for d in sorted(divisors):
    candidates = sorted(intervals + [(a + d, b + d) for a, b in intervals])
    intervals = []
    for lo, hi in candidates:
        if intervals and lo <= intervals[-1][1] + 1:
            intervals[-1] = (intervals[-1][0], max(intervals[-1][1], hi))
        else:
            intervals.append((lo, hi))

def covered(n):
    return any(lo <= n <= hi for lo, hi in intervals)

sigma = sum(divisors)
deficiency = 2 * m - sigma
assert (len(divisors), len(intervals), sigma, deficiency) == (32, 60, 8_475_840, 100)
exceptions = []
for p in range(2, (sigma - 1) // deficiency + 1):
    excess = sigma - p * deficiency
    if not covered(excess):
        exceptions.append(p)
        assert covered(excess - p)
assert exceptions == [21_189, 42_379, 63_569]
for p in (2, 5, 11, 59, 653):
    excess = sigma // (p + 1) * (p * p + p + 1) - 2 * m * p
    assert excess <= 0 or covered(excess)
```

The five excesses for repeated primes are 2,825,080 (2), 1,412,140 (5), 705,220 (11), 135,364 (59), and −52,340 (653). This calculation is finite and independent of the Lean checker results. [Amato, Hasler, Melfi and Parton](https://arxiv.org/abs/1802.07178).
