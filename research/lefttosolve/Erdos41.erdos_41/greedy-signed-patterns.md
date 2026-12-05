# Counting ordered obstructions for the greedy sequence

Let aₙ be the n-th greedy B₃ element with a₀=0. The kernel proves

$$a_n\le n+4\binom{n+4}{5}+\binom{n+3}{4}.$$

Every excluded x below aₙ has a one-copy or two-copy witness from the n earlier values, all strictly smaller than x. Sort the five one-copy witness entries as a≤b≤c≤d≤m, retaining multiplicities. If m is an added term of the signed sum for x, partition the remaining four into complementary pairs. Their differences produce three possibilities, one per unordered partition. If m is a subtracted term, the other subtracted term must be the smallest. Sorting the four entries of the two-copy witness likewise forces its unique subtracted term to be smallest.

Thus at most four outputs come from each unordered multiset of five earlier entries, and one from each unordered multiset of four. The interval below aₙ is covered by those outputs and the n earlier greedy members. `FrontierMultisetCount.numerator` proves the rising-factorial formula for multisets of arbitrary size. `FrontierSharpGreedy.polynomial` gives the exact integer inequality, with leading quintic coefficient 1/30.
