# One- and two-step path bounds from actual labels

**Status.** This is a mathematical proposal and a source-bound generator experiment. The global mod-1155 prime-edge theorem is kernel-verified in `optimized/SevenResidueTableSound.lean`; these additional label-specific steps are not. The existing v9 search and its 100,000-node archive are unchanged.

## The transformation

Let 0 ≤ α(q) ≤ 1 be a valid path coefficient: for actual odd primes p,q ≥ 5 with p+1=mq and m even, assume m α(q) ≥ 1+α(p). Its abundance weight is (q+1)/(q−α(q)). Let C(n) be the existing compositeness test, with the proved guarantee that C(p) is false for a prime p. False at a composite is harmless.

Fix K=16. At every integer q≥5, take the maximum of (i) 2/K and (ii) (1+α(mq−1))/m over m=2,4,…,14 for which C(mq−1) is false. The maximum always exists because it contains the first term. Define α′(q) as the minimum of that maximum and α(q).

For a real prime edge with m<K, its term is present in the maximum. Both the maximum and α(q) are at least (1+α(p))/m, and α′(p)≤α(p). For m≥K the maximum is at least 2/K ≥ (1+α′(p))/m, and the old inequality handles the other side of the minimum. Thus α′ satisfies the same prime-edge inequality. It lies in [0,1] and is no larger than α. Applying this argument a second time requires no additional mathematical assumption.

The new and old coefficients agree exactly when the maximum is at least α(q). Strict improvement requires 2/K < α(q) and every retained multiplier term strictly below α(q). No candidate is discarded because it merely appears unlikely to be prime. The executable test admits a proper nontrivial divisor or a Fermat witness at base 2, 3, or 5; a composite missed by all tests remains in the maximum.

The old coefficient at q is the minimum of the table coefficient and 1/2 for q≡2 mod 3 (otherwise 1), using the old H/B fallback on nonunits. The denominator at step j is 348,364,800 × 840ʲ; 840 is divisible by every even multiplier below 16. All local calculations therefore use exact integer divisions. The code avoids an expensive test when an upper bound from the previous coefficient at level zero cannot improve the maximum. The independent arithmetic checker compares the result against an exact rational implementation that loops over all seven multipliers without those early exits.

## Completed matched subtrees

Each search began with a cold label/compositeness cache. The 16 small source-bound fixtures are 12 fixed-mode fixtures and four High fixtures from the existing v9 comparison. The substantial High fixture is the complete archived subtree at preorder id 38,396, incoming prime 103. The invocation cap was 18,000 nodes or 50 seconds of search per fixture; **all** calls completed below both limits. Rank encoding was measured separately, with the search cache still warm. No complete-case search was started.

| Inputs | Steps | Nodes | Actual rank bits | Cold search seconds | Additional packing seconds |
| --- | ---: | ---: | ---: | ---: | ---: |
| 16 small fixtures | 0 | 1,168 | 2,344 | 1.86 | 0.25 |
| 16 small fixtures | 1 | 978 | 1,963 | 2.51 | 0.34 |
| 16 small fixtures | 2 | 957 | 1,921 | 1.49 | 0.17 |
| High subtree 38,396 | 0 | 13,976 | 28,308 | 23.03 | 3.14 |
| High subtree 38,396 | 1 | 11,650 | 23,613 | 16.25 | 2.10 |
| High subtree 38,396 | 2 | 11,404 | 23,104 | 17.14 | 2.25 |

On the larger example the first step removes 16.64% of the original nodes. The second step removes another 246 nodes, only 2.11% of the one-step tree. The first step used 2,012 nonzero-level cache entries and made 8,908 local compositeness queries. The second used 4,454 entries and made 13,017 such queries. The original, one-step and two-step large trees respectively needed 276,162, 222,012 and 216,550 sharp tests during search. Timings come from a shared executor and should not be interpreted as precise relative performance for small fixtures. Kernel replay might cost much more than these cached Python runs, especially if it repeatedly evaluates identical label tests; no such performance claim is made.

The independent finite arithmetic test matched the Fraction oracle on 1,515 label/level pairs. A separate exact sieve checked all 3,852 prime edges q≤5,000 with even multiplier m≤64, at every level. Of these edges 2,934 use the general m≥16 tail. Among prime q≤5,000 the first and second step strictly reduced respectively 511 and 356 previously assigned coefficients. These checks test the implementation; the ordinary prime-edge argument above explains why the transformation is valid in general.

One step appears to offer the better tradeoff for a first Lean integration. The second step was consistently smaller in these aggregates but cost more than twice the coefficient cache in the larger example. Size refers to measured nodes/bits on the specific closed subtrees. The new archived payloads are untrusted and do not provide a root certificate.
