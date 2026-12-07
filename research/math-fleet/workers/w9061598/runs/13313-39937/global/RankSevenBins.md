# Twenty-three reciprocal bins for rank seven

For the remaining two freely varying repeated primes p and q at rank seven, the marked product estimate gives 1/p + 1/q ≤ 36011561/398231183430. Put i = ⌊250000/p⌋ and j = ⌊250000/q⌋. Then i+j ≤ 22 because 250000·36011561 < 23·398231183430. A table of twenty-three integers can therefore bound the joint contribution using only the bin indices.

RankSevenBins.lean covers every integer from 8967 through 44038 in blocks of 256. It uses 151 as the largest trial divisor and retains every unclassified composite. The twelve positive powers of two suffice at the lower cutoff because 2¹³·8967 > 2²⁶. The geometric tail from 44000 onward is charged to the same bin using z ≥ max(44000, ⌊250000/(i+1)⌋+1). The file also checks the rank-six single-mark classification below 14000. Larger single marks at rank six receive a uniform bound below 102000000000 units.

The maximum over i+j ≤ 22 is 101833953337 units. Common contributions weigh at most 94743671694 units. The resulting 196577625031 units remain below the cutoff 197000000000. The earlier independent rational survey in RankSixException.md used a more precise condition on the two actual primes and gave a smaller bound.

The declarations use the ordinary Lean kernel through `decide +kernel`. The authoring workspace went offline before this new source could run locally. A separate ARM64 verification job is being prepared for this certificate and Dyadic10321.lean under stock Lean 4.33.1. The earlier scoped checks for ForestCharge, Post3967Pair and Post3967Triple already have zero-exit native receipts. The registered smooth-subset and root-mass bridge still needs to be completed.
