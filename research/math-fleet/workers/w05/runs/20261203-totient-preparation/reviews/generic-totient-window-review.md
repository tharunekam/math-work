# Independent review of the generic totient-window scanner

The reviewed core consists of research-tools/totient-window/totient.hpp and main.cpp. I found no arithmetic or internal block-boundary defect. I inspected the existing verification record and its independent Python oracles. I did not repeat the broad test run or apply an application-specific denominator schedule.

## Sieve and bounds

For a fixed positive index m in a segment ending at h, the residual starts at m. Each enumerated prime p ≤ √h visiting that index divides the residual because only powers of smaller distinct primes have been removed. Removing every factor p therefore leaves a positive residual, and the division loop terminates even for a prime index. The totient accumulator after a processed set of primes is m times the corresponding product of (p−1)/p. Its current value is still divisible by each unprocessed prime dividing m. Thus the integral subtraction implements that fraction exactly. A residual greater than one after all these primes must be one prime with exponent one, since a composite residual would have a prime divisor ≤ √m ≤ √h. Zero is emitted separately and one passes through unchanged.

The dense sieve records each composite using its smallest prime exactly once. Its multiplication takes place only when i times p is within the 32-bit endpoint. The value being written is at most i times p, so the underlying 32-bit totient multiplication cannot wrap. The product used for the guard is widened to 64 bits. In the segmented sieve, p squared fits in 64 bits even for the largest permitted base prime. Index advances inside a segment are bounded by the 32-bit block size plus one 32-bit prime, and all interval arithmetic after special handling of zero starts at a positive index. The final block returns before evaluating high+1 at the maximum index. Integer square-root corrections use division comparisons, including at perfect squares and the largest supported endpoint.

## Window and quotient

Across segments the callback retains the two preceding totients, the absolute denominator phase and the current equal-value run. The callback at first+2 uses exactly the first three emitted values and the denominator at first modulo the period. It slides by one per start. The scanner allows last at most 2^64−3, so last+2, the number of starts, the maximal run length and the qualifying-run count fit in 64 bits. The closing call to end_run includes a final qualifying run. A run record describes maximality relative to the requested start interval.

A pair of unsigned 64-bit factors always fits in 128 bits. The third multiplication is checked before it occurs. When it would overflow, successive GCD cancellations across all three factors preserve the rational quotient and exhaust the denominator exactly when it divides the raw product. A second size check then applies to the reduced integer. In the direct path the integral-divisibility check multiplies the floor quotient by the denominator, which cannot exceed the already representable raw product. A zero raw product yields zero for every permitted denominator.

## Scope and two documentation details

A successful finite scan establishes the equality-run facts only on the specified inclusive interval, for the supplied absolute-index denominator period. Relating the computed quotient to a separate mathematical sequence needs its own identity. Failed, interrupted or overflowed runs have only partial output. The README already asks users to preserve both the successful exit status and the completion record as interval evidence.

The README formula contains stray math delimiters in the text F$n$ and φ$n$. A second small qualification concerns joining independent runs with minimum length one. Its minimum required overlap is then zero, so equal qualifying records may be adjacent without overlapping. Reconstructing globally maximal runs must merge equal-valued overlapping **or adjacent** intervals. This note concerns postprocessing across separate invocations. It does not change any result from the scanner itself.

The recorded validation passes 53 totient-interval cases, 59 synthetic-window comparisons, 409 arbitrary-precision product cases, 22 integer-square-root cases and 12 invalid-input cases. Its Lean reference checks the first 33 totients. No universal mathematical conclusion follows from those tests.

The two documentation findings above were corrected in the scanner README after review. The refreshed README hash is c4407972910cdbe411de8ae09c3df3a9fbfad1ac183540b73c4f140fac30404e. The executable sources are unchanged.
