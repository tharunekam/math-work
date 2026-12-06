# Compact central layers for the certified permanent lower bound

Order the k-element column subsets by increasing bit mask. If the set bits in increasing order are c₁,...,cₖ, its zero-based rank is Σⱼ binom(cⱼ,j). Subsets with largest entry below cₖ supply binom(cₖ,k) earlier choices, and iterating on the remaining entries proves the formula. The rank after deleting cₖ is r−binom(cₖ,k). To move the deletion from cⱼ₊₁ to cⱼ, add binom(cⱼ₊₁,j)−binom(cⱼ,j). Thus all predecessor ranks are available in linear time in the size of the subset.

Two arrays of length binom(n,ceil(n/2)) store successive central layers. At every layer the scale, downward integer rounding and nonnegative recurrence are the same as in scaled-half.md. Pair the top subset with its reflected complement as before. An independent dense implementation reproduced the very same integer on all 80 test cases across orders 2 to 21. File format and certified comparisons are compatible with existing rounded packets.

A fixed initial sequence of distances permits separately checking disjoint subtrees. Every cut must extend it, and the subtree's counts must sum to (n−1−prefix length)!.
