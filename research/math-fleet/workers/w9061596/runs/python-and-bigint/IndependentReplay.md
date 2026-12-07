# Independent replay of the 1471-prefix search

The registered prefix is `{5,11,19,23,31,37,43,73,127,383,1471,1531}`. Its numerator is 15166992579077162926080 and its denominator is 9479582671675574521855. Its available odd primes are 1531, 1471, 127, 73, 43 and 31, and the sum of the 3-adic valuations of its twelve shifts is 4.

An independent BigInt implementation evaluated the 88-bit `SharpCheck` recurrence. The complete depth-first traversal visited **882,359 nodes** and returned a positive count. No branch met the low-weight window, the search horizon, or the depth limit without being pruned. At the first level, the six primes in increasing order are 2063, 3061, 3967, 4127, 4463 and 5503.

We compared the separately generated 88-bit leaf-mass tables to the literal tables in the canonical sibling proof `No37ArchivedH3`. All 264 pairs and all seven terminal terms agree exactly. The seven tiers contain 63, 60, 46, 39, 28, 21 and 7 pairs.

The signed 128-bit cutoff in the statement permits a computation at 88 bits since the prime exponent exceeds both bounds. The earlier `BalanceProfile` and `SharpCheck` results give semantic soundness, and `FastSharp.runOf_eq` identifies the efficient kernel evaluator with the ordinary recurrence. The claimed new result concerns this particular 1471/1531 prefix. The finite-sieve machinery and the 88-bit table were already public.

This is an independent numerical replay receipt. The project’s stock-verification receipt is a separate document after native elaboration finishes.
