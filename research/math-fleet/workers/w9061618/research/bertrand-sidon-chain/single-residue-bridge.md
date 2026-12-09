# A limitation of single-residue bridges

Suppose an increasing Sidon set has at most m old or exceptional points before a new CRT block. One possible way to fill its gap is to add points all in one class modulo the new prime p. Their pairwise differences are invisible to the relevant CRT projection. At cutoff N=pm² this restriction forces the entire prefix to have at most 3m elements.

Indeed, divide the points in that one class by p and round down. Their common remainder makes this an affine change of coordinates, so the quotients form a Sidon set Q contained in [0,m²]. Each ordered pair in Q is determined by its sum and which entry is larger. Consequently |Q|²≤4m²+2 and |Q|≤2m for m≥1. Add the m exceptions. If the desired quartic bound N≤C A(N)⁴ holds at this cutoff, then p≤81Cm². This rules out this method of bridging an unbounded p/m² ratio with a fixed quartic constant. Schemes using genuinely different residue classes remain outside the obstruction.

The executable enumerates every Sidon subset of [0,18], each modulus from 1 to 31, every residue and exceptional budget from 1 to 5. It uses the minimum possible exceptional set (all points outside the class), which tests every feasible input inequality. The run visited 5,035 Sidon sets and 5,393,493 admissible residue cases.
