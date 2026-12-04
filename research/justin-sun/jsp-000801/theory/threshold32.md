# A finite interval for the unrestricted 32-point case

**Corollary.** There exist 32 distinct positive real numbers with no dissociated six-subset if and only if there exist 32 distinct positive integers with the same property, all their odd elements at most 21475 and all their even elements at most 19208.

The direction from integers to reals is immediate. For the forward implication, reduce to a positive integer model by a generic rational functional on the rational span, chosen sufficiently close to the given real evaluation to preserve the signs of all nonzero ternary combinations, and by clearing denominators. Finite many strict sign inequalities and rational identities justify this choice. Alternatively the general fixed-dimension integer model in finite_height.md suffices. Divide by the common gcd to obtain P with gcd(P)=1 and at least one odd member. Let E and O denote its even and odd parts.

Under the assumed failure d(P)≤5. Any dissociated subset of E can be extended by one odd element by parity, hence d(E)≤4. The [positive bound U4=14](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch) gives |E|≤14 and |O|≥18. The same referenced small-dimension results guarantee that nine positive odd integers contain a dissociated five-subset. Therefore d(O)=d(P)=5. Choose a dissociated basis D=(b_1,…,b_5) in O. Every p∈P is a ternary combination of D, because D has maximum cardinality in P. As D⊂P and these signed representations exist, gcd(D)=gcd(P)=1.

The bound |O|≥18 also violates the proposed odd cardinality bound 2^(5−1)=16. The [published short-presentation reduction](https://erdosproblems.ai/wiki/research/erdos_963/parity_fibers) applies to this O, since the strong odd inequality in every dimension below five is already established. Its relations of support at most six span a rational space of codimension one, even when only these short relations are used. Choose an odd-support ternary representation v_x of each x∈O on D, using the five units for D. Eliminating the other generators in the presentation gives four independent relation rows in Q^5 with common kernel Q·b. They are sums of at most six signed, pairwise nonantipodal odd-support ternary vectors. Their nonzero primitive normalizations have squared norm at most 98 by row_norm_refinement.md and verify_row_bounds.py.

The exterior product of these four rows, interpreted via signed cofactors as an integer vector, is a nonzero integer multiple of b because b is primitive. For each p∈P, choose its ternary representation v_p. Hadamard's inequality therefore gives

    p = v_p·b ≤ ||v_p|| · 98².

An odd p has ||v_p||≤√5. An even p uses even support because every b_j is odd, hence at most four coordinates, giving ||v_p||≤2. Integer rounding now yields 21475 for odds and 19208 for evens. Normalization and the parity argument are essential: this conclusion uses a five-dimensional odd failure inside a full 32-point failure. The finite search over this interval remains uncompleted.
