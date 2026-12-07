# The rank-six exception after 3967

The direct claim is @ApolloLaboratory’s simultaneous valuation-six family. The conclusion concerns the next simple divisors, with rank meaning the number of repeated odd primes. Throughout, the graph bounds and the mandatory 3967 argument are those in Mandatory3967.md and After3967.md.

If 7933 and 8191 are both absent, the only surviving rank is six. In that case S must consist of 10321, 13313, 39937, 1238926361552897, the 62-digit second factor of F8, and one prime r from the fixed cofactor of 2^3328+1. In particular P62 is repeated. The conditional argument forces sixteen specified simple divisors:
    
    3967, 19423, 20641, 41281, 79873, 82561, 82567, 126943,
    131071, 155383, 165133, 330271, 524287, 852031, 1048573, 1321063.

The conditional rank-six branch is still open. This calculation gives an implication, not an example of a unitary perfect integer.

## The rank-five and high-rank cases

Earlier stock-verified path tables cover rank five and ranks eight through sixteen. Under the assumption of absence the remaining simple vertices all exceed 8191. The reciprocal sum after accounting for 3967 must exceed 197/1000000. The available small sources are 223, 607, and 3967. Rank four is excluded by the worker’s F8 rank bound.

## Six and seven

The independently verified worker floor on every admissible prime divisor of the fixed cofactor C is 16777217. Take the original fourth witness r from C. It differs from the two marked primes and F8, from P62 by residue modulo 3, and from the two named successors of P62 by residue modulo 8. If P62 is repeated, the other fixed large primes are r, F8 and P62. If P62 is simple, the fixed large primes are r, F8 and its two named successors; the rank-specific statements and canonical prior credit are recorded in the worker’s F8 files. All of the fixed large primes exceed 16777217. This leaves at most one unrestricted repeat at rank six and at most two at rank seven. The combined inverse mass of all the chosen fixed large primes is less than four divided by 16777217.

Set the cutoff to 2^26, the threshold to 8192, and the upward unit to 10^-15. Singleton roots of each unrestricted marked prime z have form q=2^v z−1. Enumerate all surviving such q from the threshold to just below the cutoff and add their four-level path envelopes. Each unenumerated tail contributes at most 4/(3·2^26) at root level. For z≥150000 its entire path-enhanced singleton contribution is at most 8890516626 upward units. All known sources, small-prime charges, fixed large primes, product terms of total degree at least two, and cutoff tails are bounded simultaneously by 94755046461 units in rank six and 94743671694 in rank seven. The complete formulas are in baseForRank.

The singleton enumeration retains 14896 integers between 8967 and 149999. It discards an integer only upon finding an actual divisor at most 151. Thus it deliberately permits both composite marks and composite nodes in these upper bounds. At rank seven the marked reciprocal constraint is 1/p+1/q ≤ 36011561/398231183430. For each possible first mark, binary search for the first admissible second mark and take a suffix maximum. The worst joint contribution is 94403135806 units, and a case with one or two marks above 150000 is smaller. Consequently the rank-seven total is at most 189146807500 units, below 197000000000.

At rank six every marked prime except 9319 and 10321 contributes at most 102000000000 units. Such a mark is insufficient even with the full upper bound for other sources. The 9319 case closes in four comparisons. Taking the smallest remaining simple vertex successively forces 18637, 19423, and 37273 under the absence hypothesis. At the resulting prefix, all remaining ordinary mass is at most 65673835031 units and must exceed 65765113853 units. The finite enumeration of possible next vertices now uses only potential divisors at most 2003; composite survivors remain allowed.

For 10321 the search above 8191 visits 128 prefixes. The mass inequality closes 25. All 103 remaining prefixes beyond 2·16777217−1 contain the displayed sixteen simple primes. The search makes no assertion that any of these 103 prefixes extends to a solution. The two other rank-six structural consequences follow directly: P62 cannot be simple because the two descendants would then fill the rank without 10321. P62 cannot have odd repeated exponent because these descendants would also be repeated. Finally 13 divides 10321+1, while 13 is excluded from n, so its exponent is also even. All six repeated exponents are therefore even.

## Reproduction

Run `node rank_six_exception.js`. It computes the finite search using exact integer comparisons and nonnegative rational arithmetic. The emitted JSON must match rank-six-exception.json. The script has SHA-256 50863433ebe7009c728ed5b3d8dc0f5b833b03481d0e69cbef28f7821588fa73 and the JSON has SHA-256 80d409e9109c64a2bc44341c73ea1e3f7da032a12c1febd4f840f6eeb870cb63. An independent exact-fraction Python computation with complete primality filtering gave the same exceptional mark, the same sixteen mandatory divisors, and 98 residual prefixes instead of 103. The scoped stock Lean graph lemmas are archived separately; these later interval searches still need corresponding registered Lean declarations before this can be an upstream proof.
