# Complete odd-prime capture for the ten-factor obstruction

The Lean source now connects every odd-prime residue class on the original 255 sample indices to the original 5,148 profiles. Classes of cardinality at most two use the arbitrary-pair allowance in the finite covering theorem. The completed source theorem `A154258.TenFactorPrimeCovers.ten_primes_required` states that any covering family with one residue class for each distinct odd prime contains at least ten primes.

All newly added Lean modules have complete proof terms and explicit axiom-audit commands. Native compilation of these extensions is pending. The nine-module 299-audit baseline remains independently queued as Actions run 48273337466.

## Exact source connections

- `TenFactorSampleValues.generated_values_exact` binds the literal sample to the two specified Fibonacci families and the six initial shifts.
- `TenFactorSmallPrimes.captured` covers all 429 odd primes below 3000. Its partition proofs identify every indexed class exactly, including singletons and pairs. The full small-prime family is durable at c12037986a52ece0ccd72bc709594d7f1221e69a.
- `CanonicalGcdCapture` extends the existing finite gcd bridge with a support containing the entire selected prime class.
- `TenFactorCanonicalAnchor000` through `TenFactorCanonicalAnchor254` instantiate the bridge with the suffix beginning at the least class index.
- `TenFactorLargePrimes.captured` chooses that least index and covers every prime at least 3000.
- `TenFactorPrimeCovers.profile_or_pair` combines exact profile capture with the free-pair cases.
- `TenFactorPrimeCovers.ten_primes_required` uses the existing label rules, `FiniteResidueCovers.card_gt_of_profile_obstruction`, and `TenFactorCertificate.nine_choices_impossible`.

## Canonical support argument

For a prime class containing at least three indices, choose its least index (a). Every difference from the anchor is supplied with an exact factorization into a positive product of factors below 3000 and a residual. A prime at least 3000 divides the difference exactly when it divides the residual.

The full selected class lies in the suffix beginning at (a). The gcd of its residuals therefore belongs to the finite suffix closure by the existing `gcd_mem_of_closed` theorem. The unique zero residual occurs at the anchor. The large class contains another index, so its gcd is positive and exceeds one.

The gcd class on the full sample equals the original prime class. In particular, it has no earlier member. The concrete profile check uses this earlier-index exclusion and identifies its exact original negative-labelled mask.

The canonical generator retains zero and omits one during its search. The Lean tables adjoin one to obtain the unpruned closure required by the generic theorem. The resulting 34,689 values and 5,836,023 distinct-generator gcd checks include all 1,406 original negative masks.

## Independent source replay

`check-canonical-capture.cjs` reads the actual Lean arrays, factor lists, gcd tables and choice functions. It independently reconstructs the Fibonacci sample, verifies all 65,025 factorization equalities and 317,954 small-factor entries, checks every closure pair, and matches all canonical masks to both the original JSON profiles and `TenFactorData.lean`. The receipt records the SHA-256 of all 258 source files in this extension.

`generate-canonical-capture.cjs` independently regenerates the canonical data and checks byte-for-byte equality of all 255 generated Lean anchor files. Both scripts operate on the exact source directory.

The earlier canonical compression source is pinned at 26714099009de1cc26ab8f8dee4d9bf094d4cf71 and its numeric receipt at 80b5dc6ce0764039d8612d94914d4ecb537ff4a0. The current replay includes the adjoined-one closure checks required by the Lean bridge.
