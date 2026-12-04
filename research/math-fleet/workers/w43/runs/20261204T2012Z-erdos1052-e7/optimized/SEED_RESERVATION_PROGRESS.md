# The large seed cannot be a pure three-bottom

The standalone theorem `SevenSeedBudget.smooth_seed_pow_impossible` passes Lean4.33.1 with exactly propext and Quot.sound in its recursive axiom audit. If a prime r is1mod2097152 and r+1=2^i3^j with1≤i andj≤7, reduction modulo4 forcesi=1. This givesr≤4373, contradicting the large-modulus residue and primality.

The HighStrong integration draft uses the accepted two/three-power decomposition and the existing three-adic budget to rule out the distinguished seed in the pure-three bottom set. Consequently the number of those bottoms is at most the remaining capacity minus one, with no extra multiplicative seed factor. The exact integrated theorem is still being checked; this note does not claim the target is solved.
