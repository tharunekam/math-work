# Any number of scaled axes and diagonals, plus one generic reflected pair

In the marked signed SL₂(ℤ/n) metric, n≥4, assume all terminal first columns lie in scaled coordinate axes, scaled diagonals, and at most one reflected pair of generic quarter-turn classes. The signed penultimate sphere has at least as many elements as the terminal sphere. Both the number of special classes and the sizes of their occupied triangular cosets are unrestricted.

Use the notation of five-nonaxial-classes.md. The common excess in an unmarked reciprocal pair of triangular scales ±a,±d, with d=a⁻¹ and a≠±d, is 4(L−ε), where A is the unmarked triangular residue set, ε=1 if 0∈A, K={0,±a,±d}, and L=|A+K|. Different reciprocal pairs never use the same scale. The proof needs the following stronger general bound:

    |A+K| ≥ min(n,|A|+4),  for A nonempty.

If the sum stabilizer is trivial this is Kneser's inequality with |K|=5. If the stabilizer H is nontrivial proper, zero and ±a lie in three different H-cosets of the odd quotient. Kneser's theorem gives |A+K|≥|A+H|+|K+H|−|H|≥|A|+2|H|≥|A|+6. A full stabilizer gives all n residues.

Each unit sheet has at most five normalized labels {0,±1,±t}. The prior gap check doubles every subset in its own closed translated grid except possibly the contiguous square {0,±1,±2}². On protected sheets the actual 0 label is absent and the four-label matching avoids the reserved row. Nonunit sheets have at most one opposite pair of labels and double inside their first-column rows. For an unmarked reciprocal scale pair whose triangular cosets are empty, there is therefore no difficulty unless one sheet has the contiguous five-label shape. Such a sheet at c forces the unique generic class pair to have coordinate magnitudes {|c|,|2c|}. Its reciprocal chart can have a contiguous shape only if |2c|=|c⁻¹| and |2c⁻¹|=|c|, forcing 4=±1 mod n, excluded at odd n≥19. (The small and even levels are already covered.) Hence at most one of these reciprocal scales needs its rotated triangular targets. Assign its axis points to themselves plus their left/right rotations in the empty triangular partner cosets, and double its corners outside both axes. The other scale uses the unrestricted matching.

Suppose instead A≠∅. If neither partner chart has the contiguous square, the two individual matching deficiencies after reserving both full axes are ≤6 each, while both unrestricted matchings have zero deficiency. For |A|≥5, L≥9 and the two deficiencies are covered by 2(L−ε)≥16. For |A|≤4, removing the already counted 2|A|−ε actual axis targets from each unrestricted matching costs at most 4|A|−2ε in total, covered by 2(L−ε). This is independent of the number of other special classes.

For the exceptional contiguous main chart divide the actual entries and the triangular A by a, so the main translation step is 1. Use x=d/a, a unit different from ±1. The secondary chart has normalized actual labels W₂⊆{0,±x}, with an additional ±1 possible exactly when x=±2: that is the only way the unique generic pair {|a|,|2a|} can meet |d|. Its step is x. Reflection permits identifying opposite signs of x.

Put I=[−3,3]. These are exactly the longitudinal axis slots in the closed neighborhood of the main source square. Let J=W₂+{0,±x}; the origin is included by allowing 0 in the candidate labels. Write k₁=|A∩I| and k₂=|A∩J|. Retaining the unrestricted 45-target matching on the main grid after removing the reserved slots costs at most 5+2k₁−ε copies. The secondary chart has zero deficiency before reserving those slots (including the extra ±1 case), so afterwards it costs at most 2k₂−ε.

If (I∩J)⊆{0}, k₁+k₂≤|A|+ε. Thus the combined deficiency is ≤5+2|A|. For |A|≤n−4, 2(L−ε)≥2|A|+6 suffices. For |A|>n−4, L=n and 2(L−ε)≥36; the two full-axis deficiencies are at most 18+6=24. This covers every such reciprocal pair.

If I∩J has a nonzero element and x≠±2, the secondary labels are just {0,±x}; the overlapping element is ±x or ±2x, equal to one of ±1,±2,±3. After excluding x=±1, the complete exceptional list up to sign is

    x ∈ {2, 3, 1/2, 3/2}.

On this list include W₂={0,±x,±1} for x=2, and {0,±x} otherwise. The complete joint matching on the two sheets is the finite certificate in verify-one-generic-pair.py. It enumerates every symmetric A₀⊆I∪J, including the empty set, reserves only those axis slots, and verifies
     
    δ₁(A₀)+δ₂(A₀) ≤ 2(min(n,|A₀|+4)−1_{0∈A₀}) ≤ 2(L−ε).

For an empty A₀ the last inequality uses the actual nonempty A. The reduction covers infinitely many moduli. For each x multiply both sheet coordinates by its denominator (1 or 2). This is invertible at every odd n. All required one-dimensional coordinates, including those in the neighborhoods and the reserved sets, are integers of absolute value at most 6: for x=2 they lie in [-4,4]; for x=3 the secondary longitudinal set lies in [-6,6]; for x=1/2 and 3/2 the doubled main interval lies in [-6,6] and the doubled secondary slots also lie there. Reduction modulo any odd n≥19 therefore preserves every equality between these labels and all adjacencies used by the finite bipartite graph. All tested masks have |A₀|≤9 and |A₀|+4<n. The representatives n=101 compute the common graph of each rational parameter. This proves the asserted descent simultaneously on every reciprocal pair, with arbitrary numbers of scaled axes and diagonals.
