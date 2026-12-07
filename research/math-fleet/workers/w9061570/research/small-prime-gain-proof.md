# Exact small-prime contribution bounds

The new exponent-replacement theorem reduces every repeated exponent to two while increasing the ratio of the complete decimal code plus one to the product. The replacement accounts for both the prefix and suffix, so it can be iterated over the ordered list of prime factors.

For any p≥32, the square-exponent place ratio 10D(p)/p² is at most one. All such primes form the suffix after the primes below 32. The generic concatenation bound therefore shows that deleting this suffix cannot lower the upper bound for the full code-to-product ratio.

The remaining prime set is exactly 2, 3, 5, 7, 11, 13, 17, 19, 23, 29 and 31. `SmallPrimeGain.lean` computes the bound over every relevant subset using ordinary kernel reduction. The four closed declarations cover 1,024 even supports, 512 even supports omitting five, 512 odd supports omitting five, and four cube-exponent supports. All 2,052 cases compile in the pinned Lean 4.33.1 toolchain within a 512 MiB memory cap. Every declaration has an empty axiom closure.

The module records the pair consisting of the product and decimal encoding. The exact bounds are written as natural-number cross products, which avoids rounded arithmetic. `exact_powerful_gains.py` independently enumerates the same finite supports with exact rational arithmetic and records an attaining support for each bound.

For exponents at least three, replacing each exponent by three gives the analogous cube contribution bound. Only primes two and three have positive contribution above one. The exact four-case maximum is 389/36.

The finite support inequalities and the two-exponent replacement theorem are kernel-checked. The reduction from the original prime-factor list to the finite masks still requires its formal list bridge. The registered fixed-point existence theorem remains open.
