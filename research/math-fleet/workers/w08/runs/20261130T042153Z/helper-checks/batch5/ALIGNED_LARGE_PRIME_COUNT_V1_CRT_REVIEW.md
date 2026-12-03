# Independent review: at least twice the width in distinct large primes

**PASS — ordinary proof, exact assembly, and guard scope; not compiled here.**

Source `AlignedLargePrimeCount.v1.lean` has SHA256
`4cc891470d46fbbde57098f6ca2dcc0f0a6852f4d47f82bcb384baa2191202d7`.
The guard has SHA256
`0f8743b0199eee613a983de242c61ad29e68749f090add9ed021a3d58e366e86`.
All five dependency slices reconstruct the source exactly, including the
repaired prime-power exclusion v2 appendix.

For each normalized factor, the checked mod-3 congruence excludes zero and one.
If its nonempty prime-divisor set were a singleton, unique prime factorization
would make it a pure power of that prime. Roughness places the prime above the
window width, and the repaired exclusion contradicts full payment. Thus every
normalized factor has at least two distinct prime divisors above the width.

The checked pairwise coprimality makes these finite prime sets disjoint across
the `L` factors. Their disjoint union therefore contains at least `2L` primes.
Every member divides a normalized factor, its corresponding window term, and
the positive descending product, and passes the required large-prime filter.
The final cardinality comparison and the named guard state this exact result.

This proof does not assume a simultaneous semiprime factorization, and does not
use the invalid uniform squared-size obstruction. It is a formalization of the
reviewed ordinary necessity, with no endpoint-existence or originality claim.
Actual compilation of this composition and its repaired exclusion dependency
remains the verification gate.
