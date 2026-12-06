# Two input heights from a larger seed set

For each of 35 coefficient pairs a,b select every fixed height x≤8192 and every 8192<x≤10^12 with squarefree kernel of (1+ax)(1+bx) at most 100000. The generalized norm equation from ArbitraryInputIntervals.md lists the latter set exactly. For each eligible height the Chinese remainder progressions select all b<c≤10^12. Keep only c with two or more positive seed heights and at most one height in the earlier x≤8192 set. This condition makes the new cohort disjoint from the earlier two-small-height search. Then the all-input projector checks every positive x≤10^120 on every selected c.

Across the 35 pairs, 110,600 additional pair/height incidences generated 23,250,538 high-height coefficient incidences. The resulting 6754 curves divide into 4560 with two marks, 2177 with three and 17 with four within the final interval. The receipt records all 17 rich rows. Examples include (1,4,11096515597) with four marks all exceeding 8192, at 17556,52670,2774128898,3698768306, and (1,2,126254789651) at 4,71064,355324,63127394824. A direct square-kernel comparison on 84 small coefficient pairs recovered the same 8436 exact heights.

Run `node high-input-seeds.mjs controls` to check the small cases. Each pair in the receipt is recovered with `node high-input-seeds.mjs a b 8192 1000000000000 1000000000000 100000 120`.
