# Excluding E484/A114 on eighteen vertices

The native order-twelve signed ceiling is E−H≤124. Each triple, ordinary or a fork-free hole, survives n−3 of the n deletions on n vertices. Rounding down at each step gives ceilings 161, 204, 255, 313, 380 and 456 on thirteen through eighteen vertices.

Let d_i be the eighteen outdegrees with sum A. Each fork has a unique source, so E+H+Σ binom(d_i,2)=816. The integer inequality binom(d,2)≥6d−21 gives E+H+6A≤1194. Adding E−H≤456 yields E+3A≤825. In particular E484/A114 would have E+3A=826.

The Lean source proves the exact deletion arithmetic, the degree inequality for every natural outdegree, its sum on a list, the eighteen-point supporting inequality and the E484/A114 exclusion from the signed and counting premises. The order-twelve census itself has separate native receipts. The committed helper was checked with upstream Lean 4.33.1 and has only propext and Quot.sound in the two reported axiom lists.
