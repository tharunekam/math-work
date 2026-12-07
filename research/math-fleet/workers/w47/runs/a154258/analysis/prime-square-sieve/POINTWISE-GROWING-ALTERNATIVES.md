# Pointwise alternatives on prime-square shells

For an odd prime m write n=m²+h, with h=F_s+F_t² an eligible shift in the shell. The original problem asks for an odd prime among the residuals n−F_i−F_j². The finite-sieve and divisibility conclusions below do not settle that primality requirement.

## The original prime center can divide at most one alternate

Let L be a positive multiple of four. For 1≤j≤J keep the square index t and advance the ordinary index from s to s+jL, giving

    r_j = m² + F_s − F_(s+jL).

Suppose F_(JL)<m and the displayed residuals are nonnegative. At most one r_j is divisible by m. In particular at least J−1 of the alternates are relatively prime to the entire exceptional square m².

To prove the bound, write d=jL/2, an even index. The identity F_(s+2d)−F_s=F_d·Lucas_(s+d) is the existing W47 factorization in `prime-index-modular-gaps/FibonacciSharedObstructions.lean`. If m divides r_j, the positive F_d is less than m, so m divides Lucas_(s+d). The identity F_(2u)=F_u·Lucas_u implies m divides F_(2(s+d)). If another positive advance k>j also returned, m would divide the gcd of the two doubled-index Fibonacci numbers. By strong divisibility that gcd divides F_((k−j)L), a positive integer smaller than m. This is a contradiction.

The earlier finite-sieve construction chooses L as a multiple of the Fibonacci period modulo the product of all primes up to B. Increase it to a multiple of four. Under the earlier explicit shell threshold m≥2^(JL+1)+2 and m>B, the older construction supplies odd B-rough r_j≥2m; the new argument removes m itself from the full factorization of all but at most one alternate. This holds uniformly for every eligible h≤2m, including h that increases with m. Translating the earliest of any three indices to the origin also shows that any prime q>F_(JL) can divide at most two residuals of a row of span JL, regardless of the input residue. See `CenterFactor.lean` and the earlier `prime-square-local-sieves/PROOF.md`.

Cassini's identity yields an additional elementary test. If m divides Lucas_u then, modulo m, 5F_u²=−4(−1)^u. The Fibonacci value F_u is invertible since m is odd. Consequently 5 must be a square modulo m when u is odd, and −5 must be a square when u is even. The parity of u equals the original s because d is even. For primes m congruent to 13 or 17 modulo 20, −1 is a square and 5 is a nonsquare, so no alternate in this height range can be divisible by m.

## Disjoint complete prime factorizations at n=m²+2

For a prescribed sieve bound B let Q=(max(B,2))!. A return of the Fibonacci state modulo Q gives t>2 with F_t≡1 modulo Q. Write D=F_t²−1, which is positive and divisible by Q. Another return, this time modulo D, supplies arbitrarily many distinct indices i>2 with F_i≡1 modulo D. Fix any required finite number of these indices. Every sufficiently large prime m exceeds D and all selected F_i+F_t².

For each i use the residuals r=m²+1−F_i and s=r−D. They are the original admissible residuals with square indices 2 and t. Both lie strictly between (m−1)² and m². Since r≡m² modulo D and m>D, both residuals have no prime factor at most B. Any prime common to r and s would divide D, which is impossible. Thus the two residuals themselves are coprime. The distinction from earlier large-coprime-divisor results matters here, since the statement concerns their complete factorizations. The threshold depends only on B and the requested menu size, uniformly in the prime m above it. See `GrowingSquareMenu.lean` and `CoprimeRoughPairs.lean`.

## Actual prime summands in the next range

The all-input computational prefix ends at 3,000,000,000,000. For every one of the 18,587 additional prime roots m between 1,732,051 and 2,000,000 inclusive, `pointwise-square-plus-two/` records an actual odd prime summand and the two eligible Fibonacci indices at n=m²+2. The first and last such inputs are 3,000,000,666,603 and 3,999,972,000,051. Every summand passed exhaustive trial division, then an independent program checked all identities and 45,005 recursive Lucas certificates. The second verifier uses only the Python standard library. These are finite pointwise certificates, with the generator, complete certificates and replay receipt at W47 commit `2d9408a6b780f058bdb11cc2057b59c078df9da7`.
