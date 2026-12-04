# Square-parameter endpoint search for Erdős 647

This search tests n(x)=360360·(215441·x²+4492018966420181444303) for every integer x from 123456789 through 391892244 inclusive. The 268435456 endpoints increase strictly and each is congruent to 16 modulo 17. The two earlier affine families consisted of multiples of 17.

Let K={1,2,3,4,5,6,8,9,10,12,18,20,24} and C=17·19·23·29. At every prime 17≤p≤71, independently try all residues b mod p. Choose b maximizing the number of x mod p for which no 360360·(Cx²+b)≡k mod p with k in K. A CRT lift combines these local maxima and enforces n≡16 mod 17. Ties use the smallest nonnegative increment in the lift. The admissible fraction of x across a full CRT period is exactly 3016440/10368719. Every x class modulo 71 is admissible. This fraction concerns only the designated small-prime conditions.

To sieve the full parameter interval, solve the quadratic congruences for primes 17≤p≤25000. Each k divides 360360, so every hit gives kp∣n−k. The divisors of kp and their complementary divisors in n−k yield at least 4τ(k)>k+2 distinct divisors since (kp)²<n−k. After sieving, factor n−k at consecutive shifts beginning at one through the first strict failure. Verify every prime in every asserted factorization from complete recursive Lucas–Pocklington certificates.

The primary implementation enumerates square roots by direct squaring. The replay independently solves (360360/k)·(Cx²+B)≡1 mod p via SymPy modular roots, visits primes in reverse order, uses a different block size and independently checks the exact survivor set. It checks all certified factorizations for the survivors and refactors every shift through the best survivor's first failure using SymPy.

Run from this directory with Python, NumPy, SymPy and GNU coreutils factor.

```sh
python3 quadratic.py
python3 replay.py
```

The primary search writes the complete `quadratic-evidence.json` and the compact `result.json`. The replay writes `replay.json`. The longest passing prefix reported in each file ranges over the post-sieve survivors. The prime sieve may reject an endpoint using a later shift.
