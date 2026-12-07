# Integer lower bounds with 32-bit subset layers at order 26

The subset recurrence has nonnegative integer coefficients. At stage k each state is a sum of at most k entries from the preceding layer, with weights at most n−1. If the previous layer has maximum M, right-shift all its entries by the same integer j chosen so that floor(M / 2ʲ) k (n−1) ≤ 2³²−1. Each discarded remainder is nonnegative. Restoring the accumulated power of two gives a lower bound on each exact state by induction. Every addition and multiplication in the shifted recurrence is exact in binary64 and every stored entry fits an unsigned 32-bit integer.

For even n the full permanent is the sum of pair products of complementary middle-layer states. All terms are nonnegative, so multiplying the two lower bounds and restoring their common scale squared preserves the lower bound. An accepted full-permutation leaf must exceed the exact natural permanent. The checker rebuilds the complete recurrence and requires equality with the recorded lower bound. Previous 52-bit packets retain their original arithmetic and replay convention.

At n = 26 the two middle-layer buffers together require 83,204,800 bytes, half the earlier allocation. The accompanying calibration compares with exact permanents for 24 small matrices and records the directed bounds for the two near-natural permutations in prefix (2, 1, 4).
