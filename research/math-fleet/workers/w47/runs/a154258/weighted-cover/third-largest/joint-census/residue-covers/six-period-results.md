# Six-period residue covers and general bounds

The integer census for six representatives tested all 37,545 capacity-admissible sorted tuples. Exactly 23,908 cover the initial cyclic fiber using at most two residue classes per representative. Exactly 21,603 also cover a normalized fiber for every proper preserved subset. The class choices may vary by subset. The latter tuples have 59 distinct joint periods. Their largest joint period, 486, occurs only for the tuple `(3,9,27,81,243,486)`. The data and manifest preserve every surviving six-tuple.

Among all 206 capacity-admissible tuples with lcm at least 486, a separate CaDiCaL check of the exact class assignments found only this tuple covers the initial fiber. It also covered every required normalized fiber. The 226 distinct Boolean instances include the recursively tested projections. The JavaScript search checked the lower lcms as well. The independent full SAT check extends through five representatives.

## Ternary extremizers

For any nonnegative integer t, take period 3^(i+1) for i=0,...,t−1. Its two residues are 3^i and 2·3^i. They specify exactly the integers whose 3-adic valuation is i. With period 2·3^t take residues 0 and 3^t. These progressions partition the integers, and each representative has a private point. For every proper subset of representatives, choose a point belonging only to a representative outside that subset. Its progression modulo the lcm of the preserved periods avoids all their classes. Restrict the original cover to that progression. Each remaining representative contributes at most two classes on the normalized step. This supplies the hereditary fiber property. The Lean module `TernaryCover.lean` proves the layer identities, coverage, disjointness and private witnesses in `Nat`.

## A bound from regular coverings

Write F(M) = Σₚ vₚ(M)(p−1). From a finite initial cover choose a minimal subcollection of individual residue classes. If J indexes the representatives supplying these classes and D is their lcm, Simpson's theorem gives F(D) ≤ 2|J|−1. Preserve all of J. The remaining normalized representatives inherit the hypothesis for every further subset. Repeat this step until the list is empty. The joint period is the product of the successive D's by normalization of lcms. The blocks partition the original representatives. Complete additivity of F consequently gives F(M) ≤ 2k−number of blocks for k positive. Since p ≤ 2^(p−1), this implies M ≤ 2^(2k−1). The argument applies the theorem only to minimal class subcovers. An original collection may have redundant progressions.

R. J. Simpson, *Regular coverings of the integers by arithmetic progressions*, Acta Arithmetica 45 (1985), 145–152. https://doi.org/10.4064/aa-45-2-145-152

## Prime-power projection

Fix a prime p, sort e_i = vₚ(r_i) in nondecreasing order, let E be the largest exponent, and put x_i = p^(E−e_i). Apply the density inequality after preserving each prefix. The remaining normalized period of r_i is a multiple of p^(e_i−e_j) after the first j representatives have been preserved. Thus x_j ≤ 2Σ_{i>j}x_i, and the initial capacity condition gives p^E ≤ 2Σ_i x_i. As x_k=1, this bounds p^E by 2·3^(k−1).

For p=2, the x_i are powers of two. A tail of t terms has sum at most 2^t−1 by induction. The next power is at most 2(2^t−1), hence at most 2^t. The initial inequality gives 2^E≤2(2^k−1)<2^(k+1), so E≤k.

## A finite interval test

For k positive periods r_i with chosen residue sets A_i, let M be their lcm. On the integers put χ_i(n) = exp(2πin/r_i). The product of all factors χ_i(n)−exp(2πia/r_i), for a in A_i, is nonzero exactly at the uncovered points. The factors for representative i multiply to a univariate polynomial of degree |A_i| in χ_i. The product therefore contains at most B = ∏ᵢ(1+|A_i|) distinct frequencies. If the function has s positive-frequency-count terms after like characters are collected, vanishing at s consecutive integers would give a Vandermonde system with distinct, nonzero nodes. Its only solution has every coefficient zero. Consequently any nonempty uncovered set meets every interval of B consecutive integers. Counting the M cyclic windows of length B gives uncovered density at least 1/B, including when B>M.

If one representative is essential in a concrete cover, deleting it leaves a nonempty set contained in its own at most two classes. Its period r satisfies r ≤ 2·3^(k−1) by comparing the density bounds. This statement bounds individual essential periods. The distinct problem of bounding the whole joint period uses additional information on how the classes intersect.

The specialization to single residue classes is the classical consecutive-interval theorem of Crittenden and Vanden Eynden. A published account of the sparse-polynomial proof is *Covering intervals with arithmetic progressions*. https://par.nsf.gov/servlets/purl/10165575

## A finite pattern and general lower construction

For k=1 through 6, the possible joint periods M are exactly those obeying w(M) ≤ k, where w(M) = v₂(M)+Σ_{p odd}vₚ(M)(p−1)/2+1_{M odd}. The successive counts are 2, 5, 11, 21, 36 and 59. Necessity beyond six is open in this calculation.

For sufficiency, start with one residual congruence and refine successively by prime factors of M. At an odd prime p, (p−1)/2 pairs of new classes cover all but one of the p refinements. At a nonterminal binary refinement use one representative to cover one child. When M is even, order the factors with a binary terminal step and cover its two children with one representative. When M is odd, add a final representative to cover the one residual class. This partition uses w(M) representatives and reaches lcm M. Extra representatives can be supplied with period one, whose normalization preserves all remaining constraints. Private points of every class in the partition give covers after any subset is preserved, as in the ternary construction.
